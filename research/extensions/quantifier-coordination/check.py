"""Rebuild and audit the Barwise–Cooper coordination checkpoint."""
import hashlib
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PINNED = {
    "atlas/model_theoretic/GQ_Properties.v":
        "db91f9f132d7f5c2e2b5c0781ff0f68181d5ba94651c94db4a2e9c8f5921ba6a",
    "CLCoordination.v":
        "07344082a8bb7fb8e6c7f1098ad1f2504961ae4329d70aeffa0815e31daab6f2",
    "ParteeRooth.v":
        "828ad911d52ad1b2d23af207734718311dec81b96dec13a7e5673d5fb37dd005",
}
LOCAL = [
    "QuantifierCoordination.v", "QuantifierCoordinationProofs.v",
    "CoordinationReading.v", "CoordinationReadingProofs.v",
]


def run(argv, directory, *, echo=True):
    print("$", shlex.join(argv), flush=True)
    proc = subprocess.run(argv, cwd=directory, text=True, capture_output=True)
    if proc.stderr:
        print(proc.stderr, end="")
    if echo or proc.returncode:
        print(proc.stdout, end="")
    proc.check_returncode()
    return proc.stdout + proc.stderr


def main():
    with tempfile.TemporaryDirectory(prefix="atlas-bc-rebuild-") as directory:
        build = Path(directory)
        run(["coqc", "--version"], build)
        flags = ["-R", "atlas", ""]
        audit = ["Set Printing Width 96."]
        names = []
        for filename in [*PINNED, *LOCAL]:
            if filename.startswith("atlas/"):
                src = ROOT.parents[2] / filename
            elif filename in PINNED:
                src = ROOT.parent / "coordination" / filename
            else:
                src = ROOT / filename
            dst = build / filename
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            if filename in PINNED and digest != PINNED[filename]:
                raise ValueError(f"Dependency differs from recorded version: {filename}")
            print(f"{digest}  {filename}", flush=True)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
            run(["coqc", "-q", *flags, filename], build, echo=False)
            if filename in LOCAL:
                module = dst.stem
                body = src.read_text()
                audit.append(f"Require {module}.")
                for statement in re.findall(r"^Definition (\w+_statement)\b", body, re.M):
                    audit.append(f"Print {module}.{statement}.")
                for result in re.findall(r"^(?:Theorem|Example|Lemma)\s+(\w+)", body, re.M):
                    names.append(f"{module}.{result}")
                    audit.extend([f"Check {module}.{result}.", f"Print Assumptions {module}.{result}."])
        summary = run(["coqchk", "-silent", "-o", *flags, *(Path(f).stem for f in LOCAL)], build)
        if "Axioms: <none>" not in summary:
            raise RuntimeError("Unexpected kernel assumptions")
        (build / "Audit.v").write_text("\n".join(audit) + "\n")
        report = run(["coqc", "-q", *flags, "Audit.v"], build)
        if report.count("Closed under the global context") != len(names):
            raise RuntimeError("An audited declaration has additional assumptions")
        print(f"Checked types and assumptions for {len(names)} declarations.")
        run([sys.executable, "check_tables.py"], ROOT)


if __name__ == "__main__":
    main()
