"""Validate the book labs from the repository root."""
from pathlib import Path
import re
import shutil
from subprocess import PIPE, STDOUT, run
import sys
from tempfile import TemporaryDirectory

from obligations import PRACTICE_BRIDGES, THEOREMS, audit_source


# The atomic run also checks the debit count when all workers finish.
RACE = "CONSTANT Recheck = {} INIT Init NEXT Next INVARIANT Safe"
PROGRESS = "SPECIFICATION {} PROPERTY EventuallyPaid CHECK_DEADLOCK FALSE"
TLC = {
    "Stale": ("Race", RACE.format("FALSE"), 12, "Invariant Safe is violated"),
    "Atomic": ("Race", RACE.format("TRUE") + " INVARIANT Completed", 0, "No error has been found"),
    "Stall": ("Progress", PROGRESS.format("Base"), 13,
              "Temporal property EventuallyPaid was violated"),
    "Fair": ("Progress", PROGRESS.format("Fair"), 0, "No error has been found"),
}
OUTPUTS = {
    "06.lean": ["(1, 0)", "(100, 0)", "(100, 7)", "noop 100 0 : Nat → Balances"],
    "07.lean": ["0", "(0, 5)", "5", "(90, 17)"],
    "08.lean": ["Conserves noop : Prop", "false"],
    "10.lean": ["22"],
    "11.lean": ["90", "100", "false"],
    "15.lean": ["some 90", "none", "none", "some 0", "some 20", "none"],
    "16.lean": ["(80, 20)", "(20, 80)", "(70, 30)"],
    "17.lean": ["{ recorded := true, debits := 1 }", "{ recorded := true, debits := 2 }"],
    "19.lean": ["Reply.duplicate", "Reply.conflict", "2", "Reply.duplicate", "Reply.conflict",
                "Reply.created", "Reply.duplicate"],
    "Stock.lean": ["{ free := 1, held := 4 }"],
    "StockReview.lean": ["4", "2"],
}
LABS = sorted(
    [f"{i:02}.ts" for i in range(1, 6)]
    + [f"{i:02}.lean" for i in [*range(6, 18), 19, 21, 24]]
    + ["Strict.lean", "Boundary.lean", "Discovery.lean", "Equivalence.lean", "Notation.lean", "Stock.lean", "StockReview.lean", "Logic.lean", "Tactics.lean"]
    + ["22.py", "23.py", "Race.tla", "Progress.tla"]
    + [f"{name}.cfg" for name in TLC]
)


def check(label, *args, expected=0, source=None, cwd=None):
    print(f"Checking {label}", flush=True)
    try:
        result = run(args, cwd=cwd, input=source, stdout=PIPE, stderr=STDOUT, text=True)
    except FileNotFoundError as error:
        raise SystemExit(f"{label}: cannot run {args[0]}. Check the installation and PATH.") from error
    if result.returncode != expected:
        raise SystemExit(f"{label}: expected exit {expected}, got {result.returncode}\n{result.stdout}")
    return result.stdout


def check_lean(path, *, requirements=None, witnesses=None, practice=False):
    name = path.name
    required = THEOREMS.get(name, {}) if requirements is None else requirements
    source = path.read_text() + "\n"
    if practice and name == "StockReview.lean":
        # The alternate proof is checked against the same equation as the reference.
        policy = Path("labs/Equivalence.lean").read_text()
        source += "namespace PolicyCheck\n" + policy + "\n" + audit_source("Equivalence.lean")
        source += PRACTICE_BRIDGES + "end PolicyCheck\n"
    source += audit_source(name, requirements=required, witnesses=witnesses, practice=practice)
    out = check(path, "lake", "env", "lean", "-DwarningAsError=true", "--stdin", source=source)
    lines = iter(out.splitlines())
    for value in ([] if practice else OUTPUTS.get(name, [])):
        if value not in lines:
            raise SystemExit(f"{path}: expected output {value!r}\n{out}")

    audited = set()
    for theorem, axioms in re.findall(
        r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
        out, re.MULTILINE,
    ):
        extra = set(axioms.split(", ")) - {"", "propext", "Quot.sound", "Classical.choice"}
        if "sorryAx" in extra:
            raise SystemExit(f"{path}: {theorem} has an incomplete proof (sorryAx)")
        if extra:
            raise SystemExit(f"{path}: {theorem} uses unexpected axioms {sorted(extra)}")
        audited.add(theorem.split(".")[-1])
    missing = required.keys() - audited
    if name in ("Stock.lean", "Release.lean") and "auditAdmission" not in audited:
        missing.add("auditAdmission")
    if missing:
        raise SystemExit(f"{path}: missing axiom reports for {sorted(missing)}\n{out}")


def check_config(path):
    required = TLC[path.stem][1]
    actual = " ".join(path.read_text().split())
    if actual != required:
        raise SystemExit(f"{path}: expected {required!r}, got {actual!r}")


def check_race(path):
    # A violation of another predicate, or a stale read after a completed
    # debit, can produce the same TLC status and invariant name.
    expected = r"""---- MODULE Race ----
EXTENDS Naturals
CONSTANT Recheck
VARIABLES pc, debits
vars == <<pc, debits>>
Workers == {1, 2}
Init == /\ pc = [i \in Workers |-> "start"]
        /\ debits = 0

Read(i) == /\ pc[i] = "start"
           /\ pc' = [pc EXCEPT ![i] =
                IF debits = 0 THEN "ready" ELSE "done"]
           /\ UNCHANGED debits

Write(i) == /\ pc[i] = "ready"
            /\ pc' = [pc EXCEPT ![i] = "done"]
            /\ debits' = IF Recheck /\ debits > 0
                         THEN debits ELSE debits + 1

Next == \/ \E i \in Workers : Read(i) \/ Write(i)
        \/ /\ \A i \in Workers : pc[i] = "done"
           /\ UNCHANGED vars

Safe == debits <= 1
Completed == (\A i \in Workers : pc[i] = "done") => debits = 1
===="""
    if path.read_text().split() != expected.split():
        raise SystemExit(f"{path}: review Read, Write, Safe and Completed against the race model")


def check_progress(path):
    # The exercise depends on deriving eventual payment from weak fairness.
    # Pin the premises and the question separately from the configuration.
    expected = r"""---- MODULE Progress ----
VARIABLE paid
Init == paid = FALSE
Pay == /\ ~paid /\ paid' = TRUE
Base == Init /\ [][Pay]_paid
Fair == Base /\ WF_paid(Pay)
EventuallyPaid == <>paid
===="""
    if path.read_text().split() != expected.split():
        raise SystemExit(f"{path}: review Base, WF_paid(Pay) and EventuallyPaid against the reference")


def check_models(jar, labs):
    with TemporaryDirectory() as work:
        for name in LABS:
            if name.endswith((".cfg", ".tla")):
                shutil.copy(labs / name, work)
        check_race(Path(work) / "Race.tla")
        check_progress(Path(work) / "Progress.tla")
        run_configs(jar, work, TLC)
        check_no_debit_mutation(jar, work)
        race = Path(work) / "Race.tla"
        original = race.read_text()
        workers = "Workers == {1, 2}"
        if original.count(workers) != 1:
            raise SystemExit("Race.tla: expected two workers in the original exercise")
        race.write_text(original.replace(workers, "Workers == {1, 2, 3}"))
        print("Repeating the race with three workers")
        run_configs(jar, work, ("Stale", "Atomic"))


def check_no_debit_mutation(jar, work):
    race = Path(work) / "Race.tla"
    source = race.read_text()
    guard = r"IF Recheck /\ debits > 0"
    if source.count(guard) != 1:
        raise SystemExit("Race.tla: review the write guard for the no-debit experiment")
    with TemporaryDirectory() as test:
        (Path(test) / race.name).write_text(source.replace(guard, "IF Recheck"))
        shutil.copy(Path(work) / "Atomic.cfg", test)
        output = check("Atomic with no debit", "java", "-cp", jar, "tlc2.TLC",
                       "-workers", "1", "-config", "Atomic.cfg", race.name,
                       expected=12, cwd=test)
        if "Invariant Completed is violated" not in output:
            raise SystemExit(f"Atomic: expected a terminal state with no debit\n{output}")


def run_configs(jar, work, configs):
    for config in configs:
        model, _, status, marker = TLC[config]
        path = Path(work) / f"{config}.cfg"
        check_config(path)
        output = check(path.name, "java", "-cp", jar, "tlc2.TLC", "-workers", "1",
                       "-config", path.name, model + ".tla", expected=status, cwd=work)
        if config == "Stale" and not re.search(r"\bdebits = 2\b", output):
            raise SystemExit(f"{path.name}: expected a trace with two debits\n{output}")
        if marker not in output:
            raise SystemExit(f"{path.name}: expected {marker!r}\n{output}")


def check_practice(folder):
    """Check the final project in memory, without requiring the reference printouts."""
    stock = folder / "Stock.lean"
    review = folder / "StockReview.lean"
    release = folder / "Release.lean"
    for path in (stock, review):
        if not path.is_file():
            raise SystemExit(f"Missing practice file: {path}")
    print("Lean reads a copy from <stdin>. Lines after your file are independent checks.")
    print("If a check fails, compare the named proof and its expected type. Treat warnings as errors.")
    # Numeric projections work for both the two-field structure and Nat × Nat.
    rules = {key: value.replace(".free", ".1").replace(".held", ".2")
             for key, value in THEOREMS[stock.name].items()}
    if release.is_file():
        separate = {key: rules.pop(key) for key in ("release_rule", "undo")}
        separate["correct"] = rules["correct"]
        check_lean(release, requirements=separate, witnesses=[], practice=True)
    check_lean(stock, requirements=rules, practice=True)
    check_lean(review, practice=True)
    optional = folder / "Equivalence.lean"
    if optional.is_file():
        check_lean(optional, practice=True)
    print("Practice project passed the independent requirements.")


def main(jar):
    labs = Path("labs")
    for name in LABS:
        path = labs / name
        if not path.is_file() or not path.read_text().strip():
            raise SystemExit(f"{path}: missing or empty lab")
    check("transfer model", "lake", "build")
    check_lean(Path("Audit.lean"))
    check_lean(Path("Review.lean"))
    for name in LABS:
        path = labs / name
        if path.suffix == ".lean":
            check_lean(path)
        elif path.suffix == ".ts":
            check(path, "node", path)
        elif path.suffix == ".py":
            check(path, sys.executable, "-E", path)
    check_models(jar, labs)
    check("verifier regression tests", sys.executable, "-m", "unittest", "-v", "test_check")
    print("All 24 chapters, the stock project and all reference labs passed.")


if __name__ == "__main__":
    if Path.cwd().resolve() != Path(__file__).resolve().parent:
        raise SystemExit("Run python3 check.py from the repository root, next to lakefile.toml.")
    if len(sys.argv) == 3 and sys.argv[1] == "--practice":
        check_practice(Path(sys.argv[2]))
        sys.exit(0)
    if len(sys.argv) == 2 and sys.argv[1] != "--practice" and not Path(sys.argv[1]).is_file():
        raise SystemExit(f"TLC JAR not found: {sys.argv[1]}. Supply the path to tla2tools.jar.")
    if len(sys.argv) != 2 or sys.argv[1] == "--practice":
        raise SystemExit("Usage: python3 check.py /path/to/tla2tools.jar | --practice DIRECTORY")
    main(Path(sys.argv[1]).resolve())
