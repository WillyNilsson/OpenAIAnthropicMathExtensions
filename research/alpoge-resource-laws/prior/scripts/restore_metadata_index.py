#!/usr/bin/env python3
"""Restore the navigation SQLite database from bundled compressed metadata.

No original Lean source, network access, or third-party Python packages are
required. The restored tables and indexes match index_corpus.py and are usable
with query_corpus.py. This restores a syntactic navigation index; it does not
check mathematical statements, elaborated dependencies, or kernel proofs.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import tempfile
import time


SCHEMA = """
CREATE TABLE modules(project TEXT,module TEXT,path TEXT,lines INTEGER,bytes INTEGER,sha256 TEXT,PRIMARY KEY(project,module));
CREATE TABLE imports(project TEXT,module TEXT,imported TEXT);
CREATE TABLE declarations(project TEXT,module TEXT,kind TEXT,name TEXT,qualified_name TEXT,line INTEGER);
"""

INDEXES = """
CREATE INDEX decl_name ON declarations(name);
CREATE INDEX decl_qualified ON declarations(qualified_name);
CREATE INDEX import_target ON imports(project,imported);
"""


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def json_lines(path: Path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        for line_number, line in enumerate(stream, 1):
            if not line.strip():
                continue
            try:
                yield line_number, json.loads(line)
            except json.JSONDecodeError as error:
                raise ValueError(f"{path.name}:{line_number}: invalid JSON") from error


def restore(metadata_dir: Path, database: Path, overwrite: bool = False) -> dict:
    if (database.exists() or database.is_symlink()) and not overwrite:
        raise FileExistsError(f"Refusing to overwrite {database}; pass --overwrite explicitly")
    modules_file = metadata_dir / "modules.jsonl.gz"
    declarations_file = metadata_dir / "declarations.jsonl.gz"
    for path in (modules_file, declarations_file):
        if not path.is_file():
            raise FileNotFoundError(f"Required metadata file is missing: {path}")
    database.parent.mkdir(parents=True, exist_ok=True)
    handle, temporary_name = tempfile.mkstemp(
        prefix=".alpoge-restore-", suffix=".sqlite", dir=database.parent
    )
    os.close(handle)
    temporary = Path(temporary_name)
    connection = None
    started = time.monotonic()
    counts = {"modules": 0, "imports": 0, "declarations": 0}
    try:
        connection = sqlite3.connect(temporary)
        connection.execute("PRAGMA journal_mode=OFF")
        connection.execute("PRAGMA synchronous=OFF")
        connection.executescript(SCHEMA)
        module_rows = []
        import_rows = []
        for line, item in json_lines(modules_file):
            if not isinstance(item, dict):
                raise ValueError(f"{modules_file.name}:{line}: expected a JSON object")
            try:
                row = tuple(item[key] for key in ("project", "module", "path", "lines", "bytes", "sha256"))
                imported = item["imports"]
            except KeyError as error:
                raise ValueError(f"{modules_file.name}:{line}: missing field {error}") from error
            if not all(isinstance(row[i], str) for i in (0, 1, 2, 5)) or not all(
                isinstance(row[i], int) and row[i] >= 0 for i in (3, 4)
            ) or not isinstance(imported, list) or not all(isinstance(x, str) for x in imported):
                raise ValueError(f"{modules_file.name}:{line}: invalid metadata field types")
            module_rows.append(row)
            import_rows.extend((row[0], row[1], name) for name in imported)
            counts["modules"] += 1
            counts["imports"] += len(imported)
            if len(module_rows) >= 4096:
                connection.executemany("INSERT INTO modules VALUES(?,?,?,?,?,?)", module_rows)
                connection.executemany("INSERT INTO imports VALUES(?,?,?)", import_rows)
                module_rows.clear()
                import_rows.clear()
        connection.executemany("INSERT INTO modules VALUES(?,?,?,?,?,?)", module_rows)
        connection.executemany("INSERT INTO imports VALUES(?,?,?)", import_rows)
        declaration_rows = []
        for line, item in json_lines(declarations_file):
            if not isinstance(item, list) or len(item) != 6 or not all(
                isinstance(value, str) for value in item[:5]
            ) or not isinstance(item[5], int) or item[5] < 1:
                raise ValueError(f"{declarations_file.name}:{line}: invalid declaration row")
            declaration_rows.append(item)
            counts["declarations"] += 1
            if len(declaration_rows) >= 4096:
                connection.executemany("INSERT INTO declarations VALUES(?,?,?,?,?,?)", declaration_rows)
                declaration_rows.clear()
        connection.executemany("INSERT INTO declarations VALUES(?,?,?,?,?,?)", declaration_rows)
        connection.executescript(INDEXES)
        connection.commit()
        connection.close()
        connection = None
        if overwrite:
            os.replace(temporary, database)
        else:
            # Atomic no-clobber publication, including a target created during
            # restoration. The temporary file is on the same filesystem.
            os.link(temporary, database)
            temporary.unlink()
    except BaseException:
        if connection is not None:
            connection.close()
        temporary.unlink(missing_ok=True)
        raise
    return {
        "status": "restored",
        "database": str(database.absolute()),
        "database_bytes": database.stat().st_size,
        "row_counts": counts,
        "metadata_sha256": {
            modules_file.name: sha256_file(modules_file),
            declarations_file.name: sha256_file(declarations_file),
        },
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "scope": "Restored syntactic navigation metadata; no original sources or proof verification required",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata-dir", type=Path, default=Path(__file__).resolve().parents[1] / "data")
    parser.add_argument("--database", type=Path, default=Path("/tmp/alpoge_restored.sqlite"))
    parser.add_argument("--overwrite", action="store_true", help="Explicitly replace an existing database")
    args = parser.parse_args()
    try:
        result = restore(args.metadata_dir.expanduser(), args.database.expanduser(), args.overwrite)
    except (OSError, ValueError, sqlite3.Error) as error:
        parser.exit(2, f"error: {error}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
