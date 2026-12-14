"""Bound the local dependency-cache attempt without touching another task's files."""
import datetime
import json
import os
import pathlib
import signal
import subprocess
import time

root = pathlib.Path(__file__).resolve().parent
source = root / "source"
env = dict(os.environ)
env["ELAN_HOME"] = "/tmp/numberfield-palomar-elan-72283e91a400"
env["MATHLIB_CACHE_DIR"] = "/tmp/numberfield-palomar-mathlib-cache-72283e91a400"
env["LEAN_NUM_THREADS"] = "2"
env["PATH"] = "/home/agent/.elan/bin:" + env["PATH"]
roots = subprocess.check_output(["python3", "tools/verify_palomar_port.py", "mathlib-roots"], cwd=source, text=True).splitlines()
command = ["lake", "exe", "cache", "get", *roots]
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
t0 = time.monotonic()
guard = None
log = root / "local-cache.log"
with log.open("w") as f:
    child = subprocess.Popen(command, cwd=source, env=env, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
    while child.poll() is None:
        disk = os.statvfs(source)
        free = disk.f_bavail * disk.f_frsize
        mem = dict(line.split(":", 1) for line in pathlib.Path("/proc/meminfo").read_text().splitlines())
        available = int(mem["MemAvailable"].split()[0]) * 1024
        if free < 500 * 1024**2:
            guard = "stopped before workspace free space fell below reserved 500 MiB"
        elif available < 750 * 1024**2:
            guard = "stopped before available system memory fell below reserved 750 MiB"
        if guard:
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            break
        time.sleep(1)
result = {"started_at_utc": started, "command": command, "seconds": round(time.monotonic()-t0, 3), "exit_code": child.returncode, "resource_guard": guard, "log": log.name}
(root / "local-cache-attempt.json").write_text(json.dumps(result, indent=2)+"\n")
print(json.dumps(result, indent=2))
