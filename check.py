"""Run from the repository root with the TLC jar as the only argument."""
from pathlib import Path
from subprocess import run, PIPE, STDOUT
from tempfile import TemporaryDirectory
import shutil
import sys


def check(*args, expected=0, message="", cwd=None):
    print(" ".join(map(str, args)), flush=True)
    result = run(args, cwd=cwd, stdout=PIPE, stderr=STDOUT, text=True)
    if result.returncode != expected or message not in result.stdout or "sorryAx" in result.stdout:
        raise SystemExit(result.stdout or f"Unexpected status {result.returncode}")


if len(sys.argv) != 2 or not Path(sys.argv[1]).is_file():
    raise SystemExit("Usage: python3 check.py /path/to/tla2tools.jar")
jar = Path(sys.argv[1]).resolve()
check("lake", "build")
check("lake", "env", "lean", "Audit.lean")
files = {f"{i:02}.ts" for i in range(1, 6)}
files.update(f"{i:02}.lean" for i in [*range(6, 18), 19, 21, 24])
files.update(["22.py", "23.py", "Race.tla", "Stale.cfg", "Atomic.cfg",
              "Progress.tla", "Stall.cfg", "Fair.cfg"])
missing = files - {p.name for p in Path("labs").glob("*") if p.is_file()}
if missing:
    raise SystemExit(f"Missing files: {sorted(missing)}")
outputs = {"06.lean": "(100, 0)", "07.lean": "(0, 5)", "08.lean": "false",
           "10.lean": "22", "11.lean": "false", "15.lean": "some 90",
           "16.lean": "(80, 20)", "17.lean": "debits := 2", "19.lean": "Reply.conflict",
           "21.lean": "Transfer.preserves_total", "24.lean": "'gap'"}
for path in sorted(Path("labs").iterdir()):
    if path.suffix == ".lean":
        check("lake", "env", "lean", "-DwarningAsError=true", path,
              message=outputs.get(path.name, ""))
    elif path.suffix == ".ts":
        check("node", path)
    elif path.suffix == ".py":
        check(sys.executable, "-E", path)

with TemporaryDirectory() as work:
    for pattern in ("*.cfg", "*.tla"):
        for path in Path("labs").glob(pattern):
            shutil.copy(path, work)
    for model, config, status, marker in [
        ("Race", "Stale", 12, "Invariant Safe is violated"),
        ("Race", "Atomic", 0, "No error has been found"),
        ("Progress", "Stall", 13, "Temporal property EventuallyPaid was violated"),
        ("Progress", "Fair", 0, "No error has been found"),
    ]:
        check("java", "-cp", jar, "tlc2.TLC", "-workers", "1",
              "-config", config + ".cfg", model + ".tla",
              expected=status, message=marker, cwd=work)
print("All 24 chapter labs matched the expected outcomes.")
