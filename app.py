import csv
import io
import json
import os
import re
import secrets
import sqlite3
import unicodedata
from datetime import datetime
from functools import wraps
from flask import Flask, Response, g, jsonify, redirect, render_template, request, session, url_for
from werkzeug.security import check_password_hash, generate_password_hash

try:
    import psycopg
    from psycopg.rows import dict_row
except ImportError:
    psycopg = None
    dict_row = None

app = Flask(__name__)
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"

DB_NAME = "integracion_v6.db"
DATABASE_URL = (os.environ.get("DATABASE_URL") or "").strip()
USE_POSTGRES = bool(DATABASE_URL)

PROCESOS = [
    "SUBLIMACION",
    "FUSIONADO",
    "TERMOFUSIONADO",
    "ESTAMPACION",
    "BORDADO",
    "HILOCAUCHO",
    "RUCHE",
    # Confección no va aquí: el lote se envía al confeccionista y no regresa.
]


# Usuarios que se crean la primera vez: (usuario, contraseña inicial, es administrador)
USUARIOS_INICIALES = [("sgil", "123", 1), ("cgomez", "123", 0)]
CLAVE_MINIMA = 6

# Opciones que el administrador puede activar o desactivar para cada usuario
PERMISOS = {
    "recibir_corte": "Recibir corte",
    "recibir_sesgos": "Recibir sesgos",
    "recibir_proceso": "Recibir de proceso",
    "despachar_proceso": "Despachar a proveedor de proceso",
    "despachar_confeccion": "Despachar a confeccionista",
    "ubicaciones": "Asignar o mover lotes en estanterías",
    "editar_mop": "Editar MOP",
    "borrar_mop": "Borrar MOP",
    "borrar_movimientos": "Borrar movimientos y despachos",
    "exportar_csv": "Exportar CSV",
}


def usuario_actual():
    """Devuelve el usuario con sesión iniciada (o None). Se consulta una vez por petición."""
    if "usuario_cargado" not in g:
        g.usuario_cargado = None
        nombre = session.get("usuario")
        if nombre:
            with get_db() as conn:
                cur = conn.cursor()
                cur.execute("SELECT * FROM usuarios WHERE usuario = ?", (nombre,))
                fila = cur.fetchone()
                # Si cambió la contraseña, las sesiones anteriores dejan de valer.
                if fila and session.get("marca") == fila["password_hash"][-16:]:
                    cur.execute("SELECT permiso FROM permisos_negados WHERE usuario = ?", (nombre,))
                    negados = {p["permiso"] for p in cur.fetchall()}
                    g.usuario_cargado = {
                        "usuario": nombre,
                        "es_admin": bool(fila["es_admin"]),
                        "debe_cambiar": bool(fila["debe_cambiar"]),
                        "permisos": set(PERMISOS) if fila["es_admin"] else set(PERMISOS) - negados,
                    }
    return g.usuario_cargado


def puede(permiso):
    u = usuario_actual()
    return bool(u) and permiso in u["permisos"]


def requiere(permiso):
    def decorador(f):
        @wraps(f)
        def wrapper(*args, **kwargs):
            if not usuario_actual():
                if request.accept_mimetypes.best == "application/json" or request.path.startswith("/api/"):
                    return jsonify({"error": "Sesión requerida"}), 401
                return redirect(url_for("login", alerta="Inicia sesión para continuar."))
            if not puede(permiso):
                if request.accept_mimetypes.best == "application/json" or request.path.startswith("/api/"):
                    return jsonify({"error": f"Sin permiso: {PERMISOS[permiso]}"}), 403
                return redirect(url_for("index", alerta=f"No tienes permiso para: {PERMISOS[permiso]}."))
            return f(*args, **kwargs)

        return wrapper

    return decorador


def solo_admin(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        u = usuario_actual()
        if not u or not u["es_admin"]:
            return redirect(url_for("index", alerta="Solo el administrador puede entrar ahí."))
        return f(*args, **kwargs)

    return wrapper


@app.context_processor
def _contexto_usuario():
    return {"usuario": usuario_actual(), "puede": puede}


@app.before_request
def _obligar_cambio_clave():
    if request.endpoint in (None, "static", "cuenta", "logout", "login"):
        return None
    u = usuario_actual()
    if u and u["debe_cambiar"]:
        return redirect(url_for("cuenta"))
    return None


def _iniciar_usuarios():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("""
            CREATE TABLE IF NOT EXISTS usuarios (
                usuario TEXT PRIMARY KEY,
                password_hash TEXT NOT NULL,
                es_admin INTEGER NOT NULL DEFAULT 0,
                debe_cambiar INTEGER NOT NULL DEFAULT 1
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS permisos_negados (
                usuario TEXT NOT NULL,
                permiso TEXT NOT NULL,
                PRIMARY KEY (usuario, permiso)
            )
        """)
        cur.execute("CREATE TABLE IF NOT EXISTS ajustes (clave TEXT PRIMARY KEY, valor TEXT NOT NULL)")
        for nombre, clave, es_admin in USUARIOS_INICIALES:
            cur.execute(
                "INSERT INTO usuarios (usuario, password_hash, es_admin, debe_cambiar) "
                "VALUES (?, ?, ?, 1) ON CONFLICT (usuario) DO NOTHING",
                (nombre, generate_password_hash(clave), es_admin),
            )
        # Clave secreta de las sesiones: la de Render o una aleatoria guardada en la base.
        cur.execute(
            "INSERT INTO ajustes (clave, valor) VALUES ('secret_key', ?) ON CONFLICT (clave) DO NOTHING",
            (secrets.token_hex(32),),
        )
        cur.execute("SELECT valor FROM ajustes WHERE clave = 'secret_key'")
        app.secret_key = os.environ.get("SECRET_KEY") or cur.fetchone()["valor"]


def _normalizar_pg_url(url):
    if url.startswith("postgres://"):
        return "postgresql://" + url[len("postgres://") :]
    return url


def _sql_a_pg(sql):
    query = sql.strip()
    query = re.sub(
        r"INTEGER\s+PRIMARY\s+KEY\s+AUTOINCREMENT",
        "SERIAL PRIMARY KEY",
        query,
        flags=re.IGNORECASE,
    )
    query = re.sub(r"\bREAL\b", "DOUBLE PRECISION", query, flags=re.IGNORECASE)
    query = query.replace("?", "%s")
    return query


class _CursorWrapper:
    def __init__(self, cur, is_postgres):
        self._cur = cur
        self._is_postgres = is_postgres

    def execute(self, sql, params=()):
        if not self._is_postgres:
            self._cur.execute(sql, params)
            return self

        sql_upper = sql.strip().upper()
        if sql_upper.startswith("PRAGMA TABLE_INFO("):
            tabla = sql.strip()[len("PRAGMA TABLE_INFO(") : -1].strip().strip('"').strip("'").lower()
            self._cur.execute(
                """
                SELECT column_name AS name
                FROM information_schema.columns
                WHERE table_schema = 'public' AND table_name = %s
                """,
                (tabla,),
            )
            return self

        pg_sql = _sql_a_pg(sql)
        self._cur.execute(pg_sql, params)
        return self

    def fetchone(self):
        return self._cur.fetchone()

    def fetchall(self):
        return self._cur.fetchall()

    def __iter__(self):
        return iter(self._cur)


class _ConnWrapper:
    def __init__(self, conn, is_postgres):
        self._conn = conn
        self._is_postgres = is_postgres

    def cursor(self):
        return _CursorWrapper(self._conn.cursor(), self._is_postgres)

    def commit(self):
        self._conn.commit()

    def rollback(self):
        self._conn.rollback()

    def close(self):
        self._conn.close()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        if exc_type:
            self._conn.rollback()
        else:
            self._conn.commit()
        self._conn.close()
        return False


def get_db():
    if USE_POSTGRES:
        if psycopg is None:
            raise RuntimeError("Falta instalar psycopg[binary] en requirements.txt para usar DATABASE_URL.")
        pg_conn = psycopg.connect(_normalizar_pg_url(DATABASE_URL), row_factory=dict_row)
        return _ConnWrapper(pg_conn, True)

    conn = sqlite3.connect(DB_NAME)
    conn.row_factory = sqlite3.Row
    return _ConnWrapper(conn, False)


def _asegurar_columna_nota(conn, tabla):
    cur = conn.cursor()
    cur.execute(f"PRAGMA table_info({tabla})")
    columnas = [row["name"] for row in cur.fetchall()]
    if "nota" not in columnas:
        cur.execute(f"ALTER TABLE {tabla} ADD COLUMN nota TEXT DEFAULT ''")


def init_db():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("""
            CREATE TABLE IF NOT EXISTS ordenes (
                mop TEXT PRIMARY KEY,
                referencia TEXT NOT NULL,
                fecha_creacion TEXT NOT NULL,
                nota TEXT DEFAULT ''
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS tallas_corte (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                mop TEXT NOT NULL,
                talla TEXT NOT NULL,
                cantidad INTEGER NOT NULL,
                UNIQUE(mop, talla)
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS bolsas_corte_proceso (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                mop TEXT NOT NULL,
                proceso TEXT NOT NULL,
                cantidad_bolsas INTEGER NOT NULL,
                estado TEXT NOT NULL,
                UNIQUE(mop, proceso)
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS sesgos (
                mop TEXT PRIMARY KEY,
                paquetes_recibidos REAL NOT NULL,
                paquetes_disponibles REAL NOT NULL,
                nota TEXT DEFAULT ''
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS ubicaciones_lotes (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                mop TEXT NOT NULL,
                detalle_lote TEXT NOT NULL,
                estanteria TEXT NOT NULL,
                fecha_actualizacion TEXT NOT NULL
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS movimientos_procesos (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                mop TEXT NOT NULL,
                proceso TEXT NOT NULL,
                tipo TEXT NOT NULL,
                proveedor TEXT NOT NULL,
                bolsa_proceso TEXT NOT NULL,
                bolsas_despachadas INTEGER NOT NULL DEFAULT 0,
                bolsas_devueltas INTEGER NOT NULL DEFAULT 0,
                soporte TEXT,
                tallas_detalle TEXT,
                nota TEXT DEFAULT '',
                fecha TEXT NOT NULL
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS despachos_confeccion (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                mop TEXT NOT NULL,
                confeccionista TEXT NOT NULL,
                bolsas_cortes TEXT NOT NULL,
                paquetes_sesgo REAL NOT NULL,
                cajas_insumos INTEGER NOT NULL,
                bolsas_insumos INTEGER NOT NULL,
                muestra_fisica TEXT NOT NULL,
                nota TEXT DEFAULT '',
                fecha TEXT NOT NULL
            )
        """)
        for tabla in ("ordenes", "sesgos", "movimientos_procesos", "despachos_confeccion"):
            _asegurar_columna_nota(conn, tabla)
        conn.commit()


def asegurar_mop(conn, mop, referencia):
    cur = conn.cursor()
    cur.execute("SELECT mop FROM ordenes WHERE mop = ?", (mop,))
    if not cur.fetchone():
        ref_final = (referencia or "SIN-REF").strip().upper()
        cur.execute(
            "INSERT INTO ordenes (mop, referencia, fecha_creacion, nota) VALUES (?, ?, ?, '')",
            (mop, ref_final, datetime.now().strftime("%Y-%m-%d %H:%M")),
        )
    elif referencia and referencia.strip() and referencia.strip().upper() != "SIN-REF":
        cur.execute(
            "UPDATE ordenes SET referencia = ? WHERE mop = ? AND referencia = 'SIN-REF'",
            (referencia.strip().upper(), mop),
        )


def registrar_ubicacion(conn, mop, detalle_lote, estanteria):
    if not estanteria:
        return
    est = estanteria.strip().upper()
    det = (detalle_lote or "LOTE GENERAL").strip().upper()
    ahora = datetime.now().strftime("%Y-%m-%d %H:%M")
    cur = conn.cursor()
    cur.execute(
        "SELECT id FROM ubicaciones_lotes WHERE mop = ? AND detalle_lote = ?",
        (mop, det),
    )
    row = cur.fetchone()
    if row:
        cur.execute(
            """
            UPDATE ubicaciones_lotes
            SET estanteria = ?, fecha_actualizacion = ?
            WHERE id = ?
            """,
            (est, ahora, row["id"]),
        )
    else:
        cur.execute(
            """
            INSERT INTO ubicaciones_lotes (mop, detalle_lote, estanteria, fecha_actualizacion)
            VALUES (?, ?, ?, ?)
            """,
            (mop, det, est, ahora),
        )


def parse_tallas(texto_tallas):
    resultado = {}
    for item in texto_tallas.split(","):
        if ":" in item:
            talla, cant = item.split(":", 1)
            talla_clean = talla.strip().upper()
            try:
                cant_num = int(cant.strip())
                if talla_clean and cant_num > 0:
                    resultado[talla_clean] = resultado.get(talla_clean, 0) + cant_num
            except ValueError:
                continue
    return resultado


def formatear_tallas_json(raw_json):
    if not raw_json:
        return "-"
    try:
        data = json.loads(raw_json)
        if not data:
            return "-"
        return ", ".join(f"{k}:{v}" for k, v in data.items())
    except Exception:
        return raw_json


def _limpiar_codigo_barra(texto):
    # El código de barras CODE128 no admite tildes ni la letra Ñ.
    plano = unicodedata.normalize("NFKD", (texto or "").upper()).encode("ascii", "ignore").decode("ascii")
    return "".join(ch if ch.isalnum() or ch in ("-", "_") else "-" for ch in plano)


def _obtener_bolsas_esperadas_mop(conn, mop_limpia):
    cur = conn.cursor()
    cur.execute("SELECT mop, referencia FROM ordenes WHERE mop = ?", (mop_limpia,))
    orden = cur.fetchone()
    if not orden:
        return None, []

    cur.execute(
        "SELECT proceso, cantidad_bolsas FROM bolsas_corte_proceso WHERE mop = ? ORDER BY id",
        (mop_limpia,),
    )
    bolsas = []
    for b in cur.fetchall():
        proc = b["proceso"]
        cant = int(b["cantidad_bolsas"] or 0)
        for i in range(1, cant + 1):
            codigo_raw = f"{mop_limpia}-{proc[:3]}-B{i}"
            bolsas.append({
                "codigo": _limpiar_codigo_barra(codigo_raw),
                "proceso": proc,
                "bolsa_label": f"Bolsa {i}/{cant}",
            })

    if not bolsas:
        bolsas.append({
            "codigo": _limpiar_codigo_barra(mop_limpia),
            "proceso": "CORTE",
            "bolsa_label": "Etiqueta general",
        })
    return orden, bolsas


def _abrir_sesion(nombre, password_hash):
    session.clear()
    session["usuario"] = nombre
    session["marca"] = password_hash[-16:]


@app.route("/login", methods=["GET", "POST"])
def login():
    alerta = request.args.get("alerta", "")

    if request.method == "POST":
        nombre = (request.form.get("usuario") or "").strip().lower()
        password = request.form.get("password") or ""
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute("SELECT password_hash FROM usuarios WHERE usuario = ?", (nombre,))
            fila = cur.fetchone()
        if fila and check_password_hash(fila["password_hash"], password):
            _abrir_sesion(nombre, fila["password_hash"])
            return redirect(url_for("index"))
        alerta = "Usuario o contraseña incorrectos."

    return render_template("login.html", alerta=alerta)


@app.route("/logout", methods=["POST"])
def logout():
    session.clear()
    return redirect(url_for("index", mensaje="Sesión cerrada. Modo solo lectura activo."))


@app.route("/cuenta", methods=["GET", "POST"])
def cuenta():
    u = usuario_actual()
    if not u:
        return redirect(url_for("login"))
    alerta = ""

    if request.method == "POST":
        actual = request.form.get("actual") or ""
        nueva = request.form.get("nueva") or ""
        repetida = request.form.get("repetida") or ""
        with get_db() as conn:
            cur = conn.cursor()
            cur.execute("SELECT password_hash FROM usuarios WHERE usuario = ?", (u["usuario"],))
            if not check_password_hash(cur.fetchone()["password_hash"], actual):
                alerta = "La contraseña actual no es correcta."
            elif len(nueva) < CLAVE_MINIMA:
                alerta = f"La nueva contraseña debe tener al menos {CLAVE_MINIMA} caracteres."
            elif nueva != repetida:
                alerta = "Las dos contraseñas nuevas no coinciden."
            elif nueva == actual:
                alerta = "La nueva contraseña debe ser diferente."
            else:
                nuevo_hash = generate_password_hash(nueva)
                cur.execute(
                    "UPDATE usuarios SET password_hash = ?, debe_cambiar = 0 WHERE usuario = ?",
                    (nuevo_hash, u["usuario"]),
                )
                _abrir_sesion(u["usuario"], nuevo_hash)
                conn.commit()
                return redirect(url_for("index", mensaje="Contraseña actualizada."))

    return render_template("cuenta.html", alerta=alerta, minimo=CLAVE_MINIMA)


@app.route("/usuarios")
@solo_admin
def usuarios():
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("SELECT usuario FROM usuarios WHERE es_admin = 0 ORDER BY usuario")
        lista = [{"usuario": f["usuario"], "negados": set()} for f in cur.fetchall()]
        for item in lista:
            cur.execute("SELECT permiso FROM permisos_negados WHERE usuario = ?", (item["usuario"],))
            item["negados"] = {p["permiso"] for p in cur.fetchall()}
    return render_template(
        "usuarios.html",
        lista=lista,
        permisos=PERMISOS,
        mensaje=request.args.get("mensaje", ""),
        alerta=request.args.get("alerta", ""),
    )


@app.route("/usuarios/crear", methods=["POST"])
@solo_admin
def crear_usuario():
    nombre = (request.form.get("usuario") or "").strip().lower()
    clave = request.form.get("password") or ""
    if not re.fullmatch(r"[a-z0-9._-]{3,30}", nombre) or len(clave) < 3:
        return redirect(url_for("usuarios", alerta="Usuario: 3 a 30 letras o números, sin espacios. Contraseña: mínimo 3."))
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("SELECT usuario FROM usuarios WHERE usuario = ?", (nombre,))
        if cur.fetchone():
            return redirect(url_for("usuarios", alerta=f"El usuario {nombre} ya existe."))
        cur.execute("DELETE FROM permisos_negados WHERE usuario = ?", (nombre,))
        cur.execute(
            "INSERT INTO usuarios (usuario, password_hash, es_admin, debe_cambiar) VALUES (?, ?, 0, 1)",
            (nombre, generate_password_hash(clave)),
        )
    return redirect(url_for("usuarios", mensaje=f"Usuario {nombre} creado."))


@app.route("/usuarios/<nombre>/<accion>", methods=["POST"])
@solo_admin
def gestionar_usuario(nombre, accion):
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("SELECT es_admin FROM usuarios WHERE usuario = ?", (nombre,))
        fila = cur.fetchone()
        if not fila or fila["es_admin"]:
            return redirect(url_for("usuarios", alerta="Usuario no válido."))

        if accion == "permisos":
            marcados = set(request.form.getlist("permiso"))
            cur.execute("DELETE FROM permisos_negados WHERE usuario = ?", (nombre,))
            for permiso in PERMISOS:
                if permiso not in marcados:
                    cur.execute("INSERT INTO permisos_negados (usuario, permiso) VALUES (?, ?)", (nombre, permiso))
            mensaje = f"Permisos de {nombre} guardados."
        elif accion == "clave":
            clave = request.form.get("password") or ""
            if len(clave) < 3:
                return redirect(url_for("usuarios", alerta="La contraseña temporal debe tener mínimo 3 caracteres."))
            cur.execute(
                "UPDATE usuarios SET password_hash = ?, debe_cambiar = 1 WHERE usuario = ?",
                (generate_password_hash(clave), nombre),
            )
            mensaje = f"Contraseña de {nombre} restablecida. La cambiará al entrar."
        elif accion == "borrar":
            cur.execute("DELETE FROM permisos_negados WHERE usuario = ?", (nombre,))
            cur.execute("DELETE FROM usuarios WHERE usuario = ?", (nombre,))
            mensaje = f"Usuario {nombre} eliminado."
        else:
            return redirect(url_for("usuarios", alerta="Acción no válida."))

    return redirect(url_for("usuarios", mensaje=mensaje))


@app.route("/api/bolsas-confeccion/<path:mop>")
@requiere("despachar_confeccion")
def api_bolsas_confeccion(mop):
    mop_limpia = mop.strip().upper()
    with get_db() as conn:
        orden, bolsas = _obtener_bolsas_esperadas_mop(conn, mop_limpia)
        if not orden:
            return jsonify({"existe": False, "mop": mop_limpia, "bolsas": []}), 404
    return jsonify({
        "existe": True,
        "mop": mop_limpia,
        "referencia": orden["referencia"],
        "total_esperadas": len(bolsas),
        "bolsas": bolsas,
    })


@app.route("/api/validar-bolsa-confeccion", methods=["POST"])
@requiere("despachar_confeccion")
def api_validar_bolsa_confeccion():
    datos = request.get_json(silent=True) or {}
    mop_limpia = (datos.get("mop") or "").strip().upper()
    codigo_raw = (datos.get("codigo") or "").strip().upper()
    ya_leidas = [
        _limpiar_codigo_barra(c)
        for c in (datos.get("ya_leidas") or [])
        if str(c).strip()
    ]
    codigo = _limpiar_codigo_barra(codigo_raw)

    if not mop_limpia or not codigo:
        return jsonify({"estado": "error", "mensaje": "Indica la MOP y el código escaneado."}), 400

    with get_db() as conn:
        orden, bolsas = _obtener_bolsas_esperadas_mop(conn, mop_limpia)
        if not orden:
            return jsonify({"estado": "error", "mensaje": f"No existe la MOP {mop_limpia}."}), 404

    esperados = {b["codigo"]: b for b in bolsas}
    if codigo in ya_leidas:
        return jsonify({
            "estado": "duplicada",
            "codigo": codigo,
            "mensaje": f"La bolsa {codigo} ya fue escaneada en este despacho.",
        })

    if codigo in esperados:
        info = esperados[codigo]
        return jsonify({
            "estado": "ok",
            "codigo": codigo,
            "proceso": info["proceso"],
            "bolsa_label": info["bolsa_label"],
            "mensaje": f"Verificada: {info['proceso']} ({info['bolsa_label']}).",
        })

    if codigo.startswith(f"{mop_limpia}-"):
        return jsonify({
            "estado": "extra",
            "codigo": codigo,
            "mensaje": f"Código {codigo} pertenece a {mop_limpia}, pero no figura en las bolsas registradas.",
        })

    return jsonify({
        "estado": "no_corresponde",
        "codigo": codigo,
        "mensaje": f"El código {codigo} no corresponde a la MOP {mop_limpia}.",
    })


@app.route("/etiquetas/<path:mop>")
def etiquetas_mop(mop):
    mop_limpia = mop.strip().upper()
    etiquetas = []

    with get_db() as conn:
        orden, bolsas = _obtener_bolsas_esperadas_mop(conn, mop_limpia)
        referencia = orden["referencia"] if orden else "SIN-REF"

        cur = conn.cursor()
        cur.execute(
            "SELECT estanteria FROM ubicaciones_lotes WHERE mop = ? ORDER BY id DESC LIMIT 1",
            (mop_limpia,),
        )
        ub_row = cur.fetchone()
        estanteria = ub_row["estanteria"] if ub_row else ""

        for b in bolsas:
            etiquetas.append({
                "mop": mop_limpia,
                "referencia": referencia,
                "proceso": b["proceso"],
                "bolsa_label": b["bolsa_label"],
                "estanteria": estanteria,
                "codigo": b["codigo"],
            })

    return render_template(
        "etiquetas.html",
        mop=mop_limpia,
        referencia=referencia,
        etiquetas=etiquetas,
    )


@app.route("/")
def index():
    mop_filtro = request.args.get("mop", "").strip().upper()
    buscar = request.args.get("buscar", "").strip().upper()
    estanteria_filtro = request.args.get("estanteria", "").strip().upper()
    hist_campo = request.args.get("hist_campo", "mop").strip().lower()
    if hist_campo not in ("fecha", "mop", "referencia"):
        hist_campo = "mop"
    hist_valor = request.args.get("hist_valor", "").strip().upper()

    pestana = request.args.get("pestana", "control").strip().lower()
    if pestana not in ("control", "recibo", "despachos", "ubicaciones", "historial", "salidas"):
        pestana = "control"

    necesita = {
        "recibo": ("recibir_corte", "recibir_sesgos", "recibir_proceso"),
        "despachos": ("despachar_proceso", "despachar_confeccion"),
        "ubicaciones": ("ubicaciones",),
    }
    if pestana in necesita and not any(puede(p) for p in necesita[pestana]):
        pestana = "control"

    alerta = request.args.get("alerta", "")
    mensaje = request.args.get("mensaje", "")

    with get_db() as conn:
        cur = conn.cursor()
        if buscar:
            cur.execute(
                """
                SELECT * FROM ordenes
                WHERE mop LIKE ? OR referencia LIKE ?
                ORDER BY fecha_creacion DESC
                """,
                (f"%{buscar}%", f"%{buscar}%"),
            )
        else:
            cur.execute("SELECT * FROM ordenes ORDER BY fecha_creacion DESC")
        ordenes = cur.fetchall()

        mop_seleccionada = mop_filtro or (ordenes[0]["mop"] if ordenes else None)

        if estanteria_filtro:
            cur.execute(
                """
                SELECT u.*, o.referencia
                FROM ubicaciones_lotes u
                LEFT JOIN ordenes o ON u.mop = o.mop
                WHERE u.estanteria LIKE ?
                ORDER BY u.estanteria ASC, u.fecha_actualizacion DESC
                """,
                (f"%{estanteria_filtro}%",),
            )
        else:
            cur.execute(
                """
                SELECT u.*, o.referencia
                FROM ubicaciones_lotes u
                LEFT JOIN ordenes o ON u.mop = o.mop
                ORDER BY u.estanteria ASC, u.fecha_actualizacion DESC
                """
            )
        todas_ubicaciones = cur.fetchall()

        historial_raw = []

        cur.execute(
            """
            SELECT mp.*, o.referencia
            FROM movimientos_procesos mp
            LEFT JOIN ordenes o ON mp.mop = o.mop
            WHERE mp.tipo = 'RECIBO'
            ORDER BY mp.id DESC
            """
        )
        for m in cur.fetchall():
            historial_raw.append({
                "fecha": m["fecha"],
                "tipo_entrada": "RECIBO PROCESO",
                "mop": m["mop"],
                "referencia": m["referencia"] or "-",
                "detalle": f"{m['proceso']} — Prov: {m['proveedor']} ({m['bolsas_devueltas']} bolsa(s))",
                "tallas": formatear_tallas_json(m["tallas_detalle"]),
                "nota": m["nota"] or "-",
            })

        cur.execute(
            """
            SELECT s.*, o.referencia, o.fecha_creacion
            FROM sesgos s
            LEFT JOIN ordenes o ON s.mop = o.mop
            ORDER BY s.mop DESC
            """
        )
        for s in cur.fetchall():
            historial_raw.append({
                "fecha": s["fecha_creacion"] or "-",
                "tipo_entrada": "RECIBO SESGOS",
                "mop": s["mop"],
                "referencia": s["referencia"] or "-",
                "detalle": f"Recibidos: {s['paquetes_recibidos']} pqte (Disp: {s['paquetes_disponibles']})",
                "tallas": "-",
                "nota": s["nota"] or "-",
            })

        cur.execute("SELECT * FROM ordenes ORDER BY fecha_creacion DESC")
        ordenes_hist = cur.fetchall()
        for o in ordenes_hist:
            cur.execute("SELECT talla, cantidad FROM tallas_corte WHERE mop = ? ORDER BY id", (o["mop"],))
            t_rows = cur.fetchall()
            cur.execute(
                "SELECT proceso, cantidad_bolsas FROM bolsas_corte_proceso WHERE mop = ? ORDER BY id",
                (o["mop"],),
            )
            b_rows = cur.fetchall()
            if t_rows or b_rows:
                t_str = ", ".join(f"{t['talla']}:{t['cantidad']}" for t in t_rows) or "-"
                b_str = ", ".join(f"{b['proceso']}:{b['cantidad_bolsas']}" for b in b_rows) or "0 bolsas"
                historial_raw.append({
                    "fecha": o["fecha_creacion"],
                    "tipo_entrada": "RECIBO CORTE",
                    "mop": o["mop"],
                    "referencia": o["referencia"],
                    "detalle": f"Bolsas corte: {b_str}",
                    "tallas": t_str,
                    "nota": o["nota"] or "-",
                })

        historial_raw.sort(key=lambda x: x["fecha"], reverse=True)

        if hist_valor:
            historial_entradas = [
                h for h in historial_raw
                if hist_valor in str(h.get(hist_campo, "")).upper()
            ]
        else:
            historial_entradas = historial_raw

        salidas_raw = []

        cur.execute(
            """
            SELECT mp.*, o.referencia
            FROM movimientos_procesos mp
            LEFT JOIN ordenes o ON mp.mop = o.mop
            WHERE mp.tipo = 'DESPACHO'
            ORDER BY mp.id DESC
            """
        )
        for m in cur.fetchall():
            salidas_raw.append({
                "fecha": m["fecha"],
                "tipo_salida": "SALIDA PROCESO",
                "mop": m["mop"],
                "referencia": m["referencia"] or "-",
                "destino": f"{m['proceso']} — {m['proveedor']}",
                "detalle": f"{m['bolsas_despachadas']} bolsa(s) | Soporte: {m['soporte'] or '-'} | Bolsa/Ref: {m['bolsa_proceso'] or '-'}",
                "nota": m["nota"] or "-",
            })

        cur.execute(
            """
            SELECT dc.*, o.referencia
            FROM despachos_confeccion dc
            LEFT JOIN ordenes o ON dc.mop = o.mop
            ORDER BY dc.id DESC
            """
        )
        for d in cur.fetchall():
            salidas_raw.append({
                "fecha": d["fecha"],
                "tipo_salida": "SALIDA CONFECCIÓN",
                "mop": d["mop"],
                "referencia": d["referencia"] or "-",
                "destino": f"Confeccionista: {d['confeccionista']}",
                "detalle": (
                    f"Cortes: {d['bolsas_cortes']} | Sesgo: {d['paquetes_sesgo']} pqte | "
                    f"Insumos: {d['cajas_insumos']} Cj, {d['bolsas_insumos']} Bl | Muestra: {d['muestra_fisica']}"
                ),
                "nota": d["nota"] or "-",
            })

        salidas_raw.sort(key=lambda x: x["fecha"], reverse=True)

        if hist_valor:
            historial_salidas = [
                s for s in salidas_raw
                if hist_valor in str(s.get(hist_campo, "")).upper()
            ]
        else:
            historial_salidas = salidas_raw

        resumen = None
        if mop_seleccionada:
            cur.execute("SELECT * FROM ordenes WHERE mop = ?", (mop_seleccionada,))
            orden_actual = cur.fetchone()
            if orden_actual:
                cur.execute(
                    "SELECT talla, cantidad FROM tallas_corte WHERE mop = ? ORDER BY id",
                    (mop_seleccionada,),
                )
                tallas = cur.fetchall()
                total_prendas_corte = sum(t["cantidad"] for t in tallas)
                tallas_texto = ", ".join(f"{t['talla']}:{t['cantidad']}" for t in tallas)

                cur.execute(
                    """
                    SELECT proceso, cantidad_bolsas, estado
                    FROM bolsas_corte_proceso
                    WHERE mop = ?
                    ORDER BY id
                    """,
                    (mop_seleccionada,),
                )
                bolsas_proceso_rows = cur.fetchall()
                bolsas_proc_map = {b["proceso"]: b["cantidad_bolsas"] for b in bolsas_proceso_rows}
                total_bolsas_corte = sum(b["cantidad_bolsas"] for b in bolsas_proceso_rows)

                cur.execute(
                    "SELECT paquetes_recibidos, paquetes_disponibles FROM sesgos WHERE mop = ?",
                    (mop_seleccionada,),
                )
                sesgo = cur.fetchone()

                cur.execute(
                    "SELECT * FROM ubicaciones_lotes WHERE mop = ? ORDER BY id DESC",
                    (mop_seleccionada,),
                )
                ubicaciones_mop = cur.fetchall()

                cur.execute(
                    "SELECT * FROM movimientos_procesos WHERE mop = ? ORDER BY id DESC",
                    (mop_seleccionada,),
                )
                mov_raw = cur.fetchall()

                crono_raw = list(reversed(mov_raw))
                despachos_pendientes_cola = {}
                diff_por_recibo_id = {}
                for m in crono_raw:
                    clave = (m["proceso"], m["proveedor"])
                    if m["tipo"] == "DESPACHO":
                        despachos_pendientes_cola.setdefault(clave, []).append(m)
                    elif m["tipo"] == "RECIBO":
                        cola = despachos_pendientes_cola.get(clave, [])
                        if cola:
                            ultimo_desp = cola.pop(0)
                            diff_por_recibo_id[m["id"]] = m["bolsas_devueltas"] - ultimo_desp["bolsas_despachadas"]

                mov_procesos = []
                for m in mov_raw:
                    item = dict(m)
                    item["tallas_legibles"] = formatear_tallas_json(m["tallas_detalle"])
                    item["diferencia_bolsas"] = diff_por_recibo_id.get(m["id"])
                    mov_procesos.append(item)

                estado_procesos = []
                procesos_abiertos = []
                for proc in PROCESOS:
                    ultimo_mov = next((x for x in reversed(crono_raw) if x["proceso"] == proc), None)
                    if not ultimo_mov:
                        estado_procesos.append({
                            "proceso": proc,
                            "estado": "SIN_MOVIMIENTO",
                            "texto": "Sin enviar",
                            "detalle": "-",
                        })
                    elif ultimo_mov["tipo"] == "DESPACHO":
                        procesos_abiertos.append(f"{proc} ({ultimo_mov['bolsas_despachadas']} bl)")
                        estado_procesos.append({
                            "proceso": proc,
                            "estado": "EN_CALLE",
                            "texto": "En proceso",
                            "detalle": f"Prov: {ultimo_mov['proveedor']} | Desp: {ultimo_mov['bolsas_despachadas']} bl | {ultimo_mov['soporte']}",
                        })
                    else:
                        dif = diff_por_recibo_id.get(ultimo_mov["id"])
                        extra_dif = ""
                        if dif is not None:
                            if dif > 0:
                                extra_dif = f" (+{dif} bolsa(s) extra)"
                            elif dif < 0:
                                extra_dif = f" ({dif} bolsa(s) menos)"
                            else:
                                extra_dif = " (igual)"
                        estado_procesos.append({
                            "proceso": proc,
                            "estado": "RECIBIDO",
                            "texto": "Recibido",
                            "detalle": f"Dev: {ultimo_mov['bolsas_devueltas']} bl{extra_dif} | Tallas: {formatear_tallas_json(ultimo_mov['tallas_detalle'])}",
                        })

                cur.execute(
                    "SELECT * FROM despachos_confeccion WHERE mop = ? ORDER BY id DESC",
                    (mop_seleccionada,),
                )
                desp_conf = cur.fetchall()

                if desp_conf:
                    ultimo_conf = desp_conf[0]
                    estado_procesos.append({
                        "proceso": "CONFECCIONISTA",
                        "estado": "ENVIADO",
                        "texto": "Lote enviado a confección",
                        "detalle": (
                            f"Conf: {ultimo_conf['confeccionista']} | Cortes: {ultimo_conf['bolsas_cortes']} "
                            f"| Sesgo: {ultimo_conf['paquetes_sesgo']} pqte"
                        ),
                    })
                else:
                    estado_procesos.append({
                        "proceso": "CONFECCIONISTA",
                        "estado": "SIN_MOVIMIENTO",
                        "texto": "Sin enviar",
                        "detalle": "-",
                    })

                total_cajas = sum(d["cajas_insumos"] for d in desp_conf)
                total_bolsas_insumos = sum(d["bolsas_insumos"] for d in desp_conf)

                resumen = {
                    "orden": orden_actual,
                    "tallas": tallas,
                    "tallas_texto": tallas_texto,
                    "total_prendas_corte": total_prendas_corte,
                    "bolsas_proceso": bolsas_proceso_rows,
                    "bolsas_proc_map": bolsas_proc_map,
                    "total_bolsas_corte": total_bolsas_corte,
                    "sesgo": sesgo,
                    "ubicaciones_mop": ubicaciones_mop,
                    "estado_procesos": estado_procesos,
                    "mov_procesos": mov_procesos,
                    "procesos_abiertos": procesos_abiertos,
                    "desp_conf": desp_conf,
                    "total_cajas": total_cajas,
                    "total_bolsas_insumos": total_bolsas_insumos,
                }

    detalle_entradas = {}
    with get_db() as conn:
        cur = conn.cursor()
        for mop in dict.fromkeys(h["mop"] for h in historial_entradas):
            cur.execute("SELECT talla, cantidad FROM tallas_corte WHERE mop = ? ORDER BY id", (mop,))
            tallas_mop = cur.fetchall()
            cur.execute(
                "SELECT * FROM movimientos_procesos WHERE mop = ? AND tipo = 'RECIBO' ORDER BY id",
                (mop,),
            )
            detalle_entradas[mop] = {
                "tallas": tallas_mop,
                "total": sum(t["cantidad"] for t in tallas_mop),
                "recibos": [
                    {
                        "fecha": r["fecha"],
                        "proveedor": r["proveedor"],
                        "proceso": r["proceso"],
                        "bolsas": r["bolsas_devueltas"],
                        "tallas": formatear_tallas_json(r["tallas_detalle"]),
                    }
                    for r in cur.fetchall()
                ],
            }

    return render_template(
        "index.html",
        detalle_entradas=detalle_entradas,
        procesos=PROCESOS,
        ordenes=ordenes,
        resumen=resumen,
        todas_ubicaciones=todas_ubicaciones,
        historial_entradas=historial_entradas,
        historial_salidas=historial_salidas,
        hist_campo=hist_campo,
        hist_valor=hist_valor,
        estanteria_filtro=estanteria_filtro,
        pestana=pestana,
        buscar=buscar,
        alerta=alerta,
        mensaje=mensaje,
    )


@app.route("/editar-mop", methods=["POST"])
@requiere("editar_mop")
def editar_mop():
    mop_actual = request.form["mop_actual"].strip().upper()
    nueva_mop = request.form["nueva_mop"].strip().upper()
    nueva_referencia = request.form["nueva_referencia"].strip().upper() or "SIN-REF"
    tallas_raw = request.form.get("tallas_texto", "").strip()
    pestana = request.form.get("pestana", "recibo")

    if not nueva_mop:
        return redirect(
            url_for("index", mop=mop_actual, pestana=pestana, alerta="La MOP no puede quedar vacía.")
        )

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("SELECT mop FROM ordenes WHERE mop = ?", (mop_actual,))
        if not cur.fetchone():
            return redirect(
                url_for("index", pestana=pestana, alerta=f"No se encontró la MOP {mop_actual}.")
            )

        if nueva_mop != mop_actual:
            cur.execute("SELECT mop FROM ordenes WHERE mop = ?", (nueva_mop,))
            if cur.fetchone():
                return redirect(
                    url_for(
                        "index",
                        mop=mop_actual,
                        pestana=pestana,
                        alerta=f"Ya existe una orden con el código {nueva_mop}.",
                    )
                )

            cur.execute(
                "INSERT INTO ordenes (mop, referencia, fecha_creacion, nota) SELECT ?, referencia, fecha_creacion, COALESCE(nota, '') FROM ordenes WHERE mop = ?",
                (nueva_mop, mop_actual),
            )
            for tabla in (
                "tallas_corte",
                "bolsas_corte_proceso",
                "sesgos",
                "ubicaciones_lotes",
                "movimientos_procesos",
                "despachos_confeccion",
            ):
                cur.execute(f"UPDATE {tabla} SET mop = ? WHERE mop = ?", (nueva_mop, mop_actual))
            cur.execute("DELETE FROM ordenes WHERE mop = ?", (mop_actual,))

        cur.execute("UPDATE ordenes SET referencia = ? WHERE mop = ?", (nueva_referencia, nueva_mop))

        cur.execute("DELETE FROM tallas_corte WHERE mop = ?", (nueva_mop,))
        for talla, cant in parse_tallas(tallas_raw).items():
            cur.execute(
                "INSERT INTO tallas_corte (mop, talla, cantidad) VALUES (?, ?, ?)",
                (nueva_mop, talla, cant),
            )

        cur.execute("DELETE FROM bolsas_corte_proceso WHERE mop = ?", (nueva_mop,))
        for proc in PROCESOS:
            campo = f"edit_bolsas_{proc.lower()}"
            try:
                cant_bolsas = int(request.form.get(campo, "0").strip())
            except ValueError:
                cant_bolsas = 0
            if cant_bolsas > 0:
                cur.execute(
                    """
                    INSERT INTO bolsas_corte_proceso (mop, proceso, cantidad_bolsas, estado)
                    VALUES (?, ?, ?, 'EN_INTEGRACION')
                    """,
                    (nueva_mop, proc, cant_bolsas),
                )

        conn.commit()

    return redirect(
        url_for("index", mop=nueva_mop, pestana=pestana, mensaje=f"MOP {nueva_mop} actualizada correctamente.")
    )


@app.route("/eliminar-mop/<mop>", methods=["POST"])
@requiere("borrar_mop")
def eliminar_mop(mop):
    mop_limpia = mop.strip().upper()
    pestana = request.form.get("pestana", "recibo")

    with get_db() as conn:
        cur = conn.cursor()
        for tabla in (
            "tallas_corte",
            "bolsas_corte_proceso",
            "sesgos",
            "ubicaciones_lotes",
            "movimientos_procesos",
            "despachos_confeccion",
            "ordenes",
        ):
            cur.execute(f"DELETE FROM {tabla} WHERE mop = ?", (mop_limpia,))
        conn.commit()

    return redirect(
        url_for("index", pestana=pestana, mensaje=f"Se eliminó la MOP {mop_limpia} y todos sus registros.")
    )


@app.route("/recibir-corte", methods=["POST"])
@requiere("recibir_corte")
def recibir_corte():
    mop = request.form["mop"].strip().upper()
    referencia = request.form["referencia"].strip().upper()
    tallas_raw = request.form["tallas"].strip()
    estanteria = request.form.get("estanteria", "").strip().upper()
    nota = request.form.get("nota", "").strip()
    generar_codigos = request.form.get("generar_codigos") == "1"

    tallas = parse_tallas(tallas_raw)
    bolsas_por_proceso = {}
    for proc in PROCESOS:
        campo = f"bolsas_{proc.lower()}"
        cant_str = request.form.get(campo, "0").strip()
        try:
            cant_bolsas = int(cant_str)
        except ValueError:
            cant_bolsas = 0
        if cant_bolsas > 0:
            bolsas_por_proceso[proc] = cant_bolsas

    with get_db() as conn:
        asegurar_mop(conn, mop, referencia)
        cur = conn.cursor()
        if nota:
            cur.execute("UPDATE ordenes SET nota = ? WHERE mop = ?", (nota, mop))

        for talla, cant in tallas.items():
            if USE_POSTGRES:
                cur.execute(
                    """
                    INSERT INTO tallas_corte (mop, talla, cantidad)
                    VALUES (?, ?, ?)
                    ON CONFLICT(mop, talla) DO UPDATE SET cantidad = tallas_corte.cantidad + EXCLUDED.cantidad
                    """,
                    (mop, talla, cant),
                )
            else:
                cur.execute(
                    """
                    INSERT INTO tallas_corte (mop, talla, cantidad)
                    VALUES (?, ?, ?)
                    ON CONFLICT(mop, talla) DO UPDATE SET cantidad = cantidad + excluded.cantidad
                    """,
                    (mop, talla, cant),
                )

        for proc, cant_bolsas in bolsas_por_proceso.items():
            if USE_POSTGRES:
                cur.execute(
                    """
                    INSERT INTO bolsas_corte_proceso (mop, proceso, cantidad_bolsas, estado)
                    VALUES (?, ?, ?, 'EN_INTEGRACION')
                    ON CONFLICT(mop, proceso) DO UPDATE
                    SET cantidad_bolsas = bolsas_corte_proceso.cantidad_bolsas + EXCLUDED.cantidad_bolsas
                    """,
                    (mop, proc, cant_bolsas),
                )
            else:
                cur.execute(
                    """
                    INSERT INTO bolsas_corte_proceso (mop, proceso, cantidad_bolsas, estado)
                    VALUES (?, ?, ?, 'EN_INTEGRACION')
                    ON CONFLICT(mop, proceso) DO UPDATE
                    SET cantidad_bolsas = cantidad_bolsas + excluded.cantidad_bolsas
                    """,
                    (mop, proc, cant_bolsas),
                )

        if estanteria:
            resumen_bolsas = ", ".join(f"{p}: {c} bl" for p, c in bolsas_por_proceso.items())
            detalle = f"CORTE ({resumen_bolsas})" if resumen_bolsas else "CORTE GENERAL"
            registrar_ubicacion(conn, mop, detalle, estanteria)

        conn.commit()

    if generar_codigos:
        return redirect(url_for("etiquetas_mop", mop=mop))

    return redirect(
        url_for(
            "index",
            mop=mop,
            pestana="recibo",
            mensaje=f"Recibo de corte registrado para {mop}.",
        )
    )


@app.route("/recibir-sesgos", methods=["POST"])
@requiere("recibir_sesgos")
def recibir_sesgos():
    mop = request.form["mop"].strip().upper()
    referencia = request.form.get("referencia", "").strip().upper() or "SIN-REF"
    paquetes_sesgo = float(request.form.get("paquetes_sesgo") or 0)
    estanteria = request.form.get("estanteria", "").strip().upper()
    nota = request.form.get("nota", "").strip()

    if paquetes_sesgo <= 0:
        return redirect(
            url_for(
                "index",
                mop=mop,
                pestana="recibo",
                alerta="Ingresa una cantidad de paquetes de sesgo mayor a 0.",
            )
        )

    with get_db() as conn:
        asegurar_mop(conn, mop, referencia)
        cur = conn.cursor()
        cur.execute("SELECT paquetes_disponibles, nota FROM sesgos WHERE mop = ?", (mop,))
        row = cur.fetchone()
        if row:
            nota_final = nota or row["nota"] or ""
            cur.execute(
                """
                UPDATE sesgos
                SET paquetes_recibidos = paquetes_recibidos + ?,
                    paquetes_disponibles = paquetes_disponibles + ?,
                    nota = ?
                WHERE mop = ?
                """,
                (paquetes_sesgo, paquetes_sesgo, nota_final, mop),
            )
        else:
            cur.execute(
                "INSERT INTO sesgos (mop, paquetes_recibidos, paquetes_disponibles, nota) VALUES (?, ?, ?, ?)",
                (mop, paquetes_sesgo, paquetes_sesgo, nota),
            )

        if estanteria:
            registrar_ubicacion(conn, mop, f"SESGOS ({paquetes_sesgo} PQTE)", estanteria)

        conn.commit()

    return redirect(
        url_for(
            "index",
            mop=mop,
            pestana="recibo",
            mensaje=f"Recibo de {paquetes_sesgo} paquetes de sesgo registrado para {mop}.",
        )
    )


@app.route("/recibir-proceso", methods=["POST"])
@requiere("recibir_proceso")
def recibir_proceso():
    mop = request.form["mop"].strip().upper()
    referencia = request.form.get("referencia", "").strip().upper() or "SIN-REF"
    proceso = request.form["proceso"].strip().upper()
    proveedor = request.form["proveedor"].strip().upper()
    bolsa_proceso = (request.form.get("bolsa_proceso") or "DEVOLUCION").strip().upper()
    bolsas_devueltas = int(request.form.get("bolsas_devueltas") or 0)
    tallas_raw = request.form.get("tallas_recibidas", "").strip()
    estanteria = request.form.get("estanteria", "").strip().upper()
    nota = request.form.get("nota", "").strip()
    tallas_dict = parse_tallas(tallas_raw)
    ahora = datetime.now().strftime("%Y-%m-%d %H:%M")

    with get_db() as conn:
        asegurar_mop(conn, mop, referencia)
        cur = conn.cursor()
        cur.execute(
            """
            INSERT INTO movimientos_procesos
            (mop, proceso, tipo, proveedor, bolsa_proceso, bolsas_despachadas, bolsas_devueltas, soporte, tallas_detalle, nota, fecha)
            VALUES (?, ?, 'RECIBO', ?, ?, 0, ?, NULL, ?, ?, ?)
            """,
            (
                mop,
                proceso,
                proveedor,
                bolsa_proceso,
                bolsas_devueltas,
                json.dumps(tallas_dict, ensure_ascii=False),
                nota,
                ahora,
            ),
        )

        cur.execute(
            "SELECT cantidad_bolsas FROM bolsas_corte_proceso WHERE mop = ? AND proceso = ?",
            (mop, proceso),
        )
        row_bp = cur.fetchone()
        if row_bp:
            nueva_cant = max(0, row_bp["cantidad_bolsas"] + bolsas_devueltas)
            cur.execute(
                "UPDATE bolsas_corte_proceso SET cantidad_bolsas = ? WHERE mop = ? AND proceso = ?",
                (nueva_cant, mop, proceso),
            )
        elif bolsas_devueltas > 0:
            cur.execute(
                """
                INSERT INTO bolsas_corte_proceso (mop, proceso, cantidad_bolsas, estado)
                VALUES (?, ?, ?, 'EN_INTEGRACION')
                """,
                (mop, proceso, bolsas_devueltas),
            )

        if estanteria:
            registrar_ubicacion(conn, mop, f"{proceso} ({bolsas_devueltas} BL DEV)", estanteria)
        conn.commit()

    return redirect(
        url_for(
            "index",
            mop=mop,
            pestana="recibo",
            mensaje=f"Recibo de {proceso} registrado ({bolsas_devueltas} bolsa(s) devueltas) para {mop}.",
        )
    )


@app.route("/despachar-proceso", methods=["POST"])
@requiere("despachar_proceso")
def despachar_proceso():
    mop = request.form["mop"].strip().upper()
    referencia = request.form.get("referencia", "").strip().upper() or "SIN-REF"
    proceso = request.form["proceso"].strip().upper()
    proveedor = request.form["proveedor"].strip().upper()
    bolsa_proceso = (request.form.get("bolsa_proceso") or "DESPACHO").strip().upper()
    bolsas_despachadas = int(request.form.get("bolsas_despachadas") or 1)
    lleva_muestra = (request.form.get("lleva_muestra") or "AUTO").strip().upper()
    nota = request.form.get("nota", "").strip()
    ahora = datetime.now().strftime("%Y-%m-%d %H:%M")

    if lleva_muestra == "SI":
        soporte = "MUESTRA_FISICA"
    elif lleva_muestra == "NO":
        soporte = "SIN_MUESTRA"
    else:
        soporte = "TRAZO" if proceso == "FUSIONADO" else "MUESTRA_FISICA"

    with get_db() as conn:
        asegurar_mop(conn, mop, referencia)
        cur = conn.cursor()
        cur.execute(
            """
            INSERT INTO movimientos_procesos
            (mop, proceso, tipo, proveedor, bolsa_proceso, bolsas_despachadas, bolsas_devueltas, soporte, tallas_detalle, nota, fecha)
            VALUES (?, ?, 'DESPACHO', ?, ?, ?, 0, ?, NULL, ?, ?)
            """,
            (mop, proceso, proveedor, bolsa_proceso, bolsas_despachadas, soporte, nota, ahora),
        )
        conn.commit()

    return redirect(
        url_for(
            "index",
            mop=mop,
            pestana="despachos",
            mensaje=f"Despacho a {proceso} registrado ({bolsas_despachadas} bolsa(s) | Soporte: {soporte}).",
        )
    )


@app.route("/despachar-confeccion", methods=["POST"])
@requiere("despachar_confeccion")
def despachar_confeccion():
    mop = request.form["mop"].strip().upper()
    confeccionista = request.form["confeccionista"].strip().upper()
    bolsas_cortes_raw = request.form["bolsas_cortes"].strip().upper()
    paquetes_sesgo = float(request.form.get("paquetes_sesgo") or 0)
    cajas_insumos = int(request.form.get("cajas_insumos") or 0)
    bolsas_insumos = int(request.form.get("bolsas_insumos") or 0)
    muestra_fisica = request.form["muestra_fisica"].strip().upper()
    nota = request.form.get("nota", "").strip()
    confirmar_faltantes = request.form.get("confirmar_faltantes") == "1"
    verificadas_json = (request.form.get("bolsas_verificadas_json") or "").strip()
    ahora = datetime.now().strftime("%Y-%m-%d %H:%M")

    verificadas = []
    if verificadas_json:
        try:
            parsed = json.loads(verificadas_json)
            if isinstance(parsed, list):
                verificadas = [_limpiar_codigo_barra(c) for c in parsed if str(c).strip()]
        except Exception:
            verificadas = []

    with get_db() as conn:
        orden, esperadas_lista = _obtener_bolsas_esperadas_mop(conn, mop)
        esperados_set = {b["codigo"] for b in esperadas_lista}

        if orden and esperados_set:
            if not verificadas:
                return redirect(
                    url_for(
                        "index",
                        mop=mop,
                        pestana="despachos",
                        alerta=(
                            f"Debes escanear las bolsas de {mop} antes de despachar a confección "
                            f"(faltan {len(esperados_set)})."
                        ),
                    )
                )
            faltantes = sorted(esperados_set - set(verificadas))
            if faltantes and not confirmar_faltantes:
                return redirect(
                    url_for(
                        "index",
                        mop=mop,
                        pestana="despachos",
                        alerta=(
                            f"Faltan {len(faltantes)} bolsa(s) por escanear en {mop}: "
                            f"{', '.join(faltantes)}. Marca 'Confirmar envío con faltantes' para despachar."
                        ),
                    )
                )
            if faltantes:
                nota_faltantes = f"[FALTANTES LECTOR: {', '.join(faltantes)}]"
                nota = f"{nota} {nota_faltantes}".strip()

            extras = sorted(set(verificadas) - esperados_set)
            if extras:
                nota_extras = f"[EXTRAS LECTOR: {', '.join(extras)}]"
                nota = f"{nota} {nota_extras}".strip()

            bolsas_cortes = ", ".join(dict.fromkeys(verificadas))
        else:
            bolsas_cortes = bolsas_cortes_raw

        asegurar_mop(conn, mop, "SIN-REF")
        cur = conn.cursor()
        if paquetes_sesgo > 0:
            cur.execute("SELECT paquetes_disponibles FROM sesgos WHERE mop = ?", (mop,))
            row = cur.fetchone()
            disp = row["paquetes_disponibles"] if row else 0
            if disp < paquetes_sesgo:
                return redirect(
                    url_for(
                        "index",
                        mop=mop,
                        pestana="despachos",
                        alerta=(
                            f"Paquetes de sesgo insuficientes para {mop}: "
                            f"disponible {disp}, solicitado {paquetes_sesgo}."
                        ),
                    )
                )
            cur.execute(
                "UPDATE sesgos SET paquetes_disponibles = paquetes_disponibles - ? WHERE mop = ?",
                (paquetes_sesgo, mop),
            )

        cur.execute(
            """
            INSERT INTO despachos_confeccion
            (mop, confeccionista, bolsas_cortes, paquetes_sesgo, cajas_insumos, bolsas_insumos, muestra_fisica, nota, fecha)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                mop,
                confeccionista,
                bolsas_cortes,
                paquetes_sesgo,
                cajas_insumos,
                bolsas_insumos,
                muestra_fisica,
                nota,
                ahora,
            ),
        )
        conn.commit()

    return redirect(
        url_for(
            "index",
            mop=mop,
            pestana="despachos",
            mensaje=f"Despacho a confeccionista {confeccionista} registrado para {mop}.",
        )
    )


@app.route("/guardar-ubicacion", methods=["POST"])
@requiere("ubicaciones")
def guardar_ubicacion():
    mop = request.form["mop"].strip().upper()
    referencia = request.form.get("referencia", "").strip().upper() or "SIN-REF"
    detalle_lote = request.form["detalle_lote"].strip().upper()
    estanteria = request.form["estanteria"].strip().upper()

    with get_db() as conn:
        asegurar_mop(conn, mop, referencia)
        registrar_ubicacion(conn, mop, detalle_lote, estanteria)
        conn.commit()

    return redirect(
        url_for(
            "index",
            mop=mop,
            pestana="ubicaciones",
            mensaje=f"Lote {detalle_lote} de {mop} ubicado en estantería {estanteria}.",
        )
    )


@app.route("/eliminar-movimiento-proceso/<int:mov_id>", methods=["POST"])
@requiere("borrar_movimientos")
def eliminar_movimiento_proceso(mov_id):
    mop = request.form.get("mop", "").strip().upper()
    pestana = request.form.get("pestana", "despachos")
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("DELETE FROM movimientos_procesos WHERE id = ?", (mov_id,))
        conn.commit()
    return redirect(url_for("index", mop=mop, pestana=pestana, mensaje="Movimiento de proceso eliminado."))


@app.route("/eliminar-despacho-conf/<int:desp_id>", methods=["POST"])
@requiere("borrar_movimientos")
def eliminar_despacho_conf(desp_id):
    mop = request.form.get("mop", "").strip().upper()
    pestana = request.form.get("pestana", "despachos")
    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("SELECT paquetes_sesgo FROM despachos_confeccion WHERE id = ?", (desp_id,))
        row = cur.fetchone()
        if row and row["paquetes_sesgo"] > 0:
            cur.execute(
                "UPDATE sesgos SET paquetes_disponibles = paquetes_disponibles + ? WHERE mop = ?",
                (row["paquetes_sesgo"], mop),
            )
        cur.execute("DELETE FROM despachos_confeccion WHERE id = ?", (desp_id,))
        conn.commit()
    return redirect(
        url_for("index", mop=mop, pestana=pestana, mensaje="Despacho a confección eliminado y sesgo devuelto.")
    )


@app.route("/exportar-csv")
@requiere("exportar_csv")
def exportar_csv():
    output = io.StringIO()
    writer = csv.writer(output)
    writer.writerow(["Tipo Registro", "MOP", "Detalle 1", "Detalle 2", "Detalle 3", "Detalle 4", "Nota", "Fecha"])

    with get_db() as conn:
        cur = conn.cursor()
        cur.execute("SELECT * FROM movimientos_procesos ORDER BY id")
        for r in cur.fetchall():
            cant_bolsas = r["bolsas_despachadas"] if r["tipo"] == "DESPACHO" else r["bolsas_devueltas"]
            writer.writerow([
                f"PROCESO_{r['tipo']}",
                r["mop"],
                r["proceso"],
                r["proveedor"],
                f"Bolsas: {cant_bolsas} | Ref/Bolsa: {r['bolsa_proceso']} | Soporte: {r['soporte'] or '-'}",
                formatear_tallas_json(r["tallas_detalle"]),
                r["nota"] or "",
                r["fecha"],
            ])
        cur.execute("SELECT * FROM despachos_confeccion ORDER BY id")
        for d in cur.fetchall():
            writer.writerow([
                "DESPACHO_CONFECCION",
                d["mop"],
                d["confeccionista"],
                f"Bolsas corte: {d['bolsas_cortes']}",
                f"Sesgo: {d['paquetes_sesgo']} pqtes",
                f"Insumos: {d['cajas_insumos']} cajas, {d['bolsas_insumos']} bolsas | Muestra: {d['muestra_fisica']}",
                d["nota"] or "",
                d["fecha"],
            ])
        cur.execute("SELECT * FROM ubicaciones_lotes ORDER BY id")
        for u in cur.fetchall():
            writer.writerow([
                "UBICACION_LOTE",
                u["mop"],
                f"Estantería: {u['estanteria']}",
                f"Lote/Bolsa: {u['detalle_lote']}",
                "-",
                "-",
                "",
                u["fecha_actualizacion"],
            ])

    return Response(
        output.getvalue(),
        mimetype="text/csv",
        headers={"Content-Disposition": "attachment; filename=logistica_integracion.csv"},
    )


init_db()
_iniciar_usuarios()

if __name__ == "__main__":
    app.run(debug=True, port=5000)