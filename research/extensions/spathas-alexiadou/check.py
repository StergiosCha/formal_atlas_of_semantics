"""Rebuild the Spathas–Alexiadou study from the Atlas checkout."""
import argparse
import hashlib
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DEPENDENCIES = [
    "atlas/model_theoretic/GQ_Properties.v",
    "atlas/model_theoretic/Scale_Structure.v",
]
STUDY = ["MeasurementScale.v", "SA_Measurement.v", "SA_Proofs.v"]


def run(command, cwd):
    print("$", shlex.join(command), flush=True)
    result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    for line in result.stdout.splitlines():
        print(line.rstrip())
    result.check_returncode()
    return result.stdout


def declarations(source, kind):
    return re.findall(r"^" + kind + r" (\w+)\s*:", source, flags=re.MULTILINE)


def rebuild():
    with tempfile.TemporaryDirectory(prefix="sa-measurement-") as tmp:
        work = Path(tmp)
        for name in DEPENDENCIES:
            content = (ROOT / name).read_bytes()
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        study = work / "study"
        study.mkdir()
        for name in STUDY:
            (study / name).write_bytes((HERE / name).read_bytes())

        for name in DEPENDENCIES + ["study/" + f for f in STUDY]:
            print(hashlib.sha256((work / name).read_bytes()).hexdigest(), Path(name).name)
        run(["coqc", "--version"], work)
        paths = ["-Q", "atlas", "", "-Q", "study", "Measurement"]
        for name in DEPENDENCIES + ["study/" + f for f in STUDY]:
            run(["coqc", "-q", *paths, name], work)

        proofs = declarations((study / "SA_Proofs.v").read_text(), "Theorem")
        examples = declarations((study / "SA_Measurement.v").read_text(), "Example")
        statements = set(re.findall(r"^Definition (\w+)_statement : Prop", (study / "SA_Measurement.v").read_text(), re.M))
        if not proofs or set(proofs) != statements or not examples:
            raise ValueError("Each study statement must have a theorem of the same name")
        audit = ["From Measurement Require Import SA_Measurement SA_Proofs."]
        for name in proofs:
            audit.append(f"Print {name}_statement.")
        for name in proofs + examples:
            audit.extend([f"Check {name}.", f"Print Assumptions {name}."])
        (study / "AssumptionAudit.v").write_text("\n".join(audit) + "\n")
        output = run(["coqc", "-q", *paths, "study/AssumptionAudit.v"], work)
        if output.count("Closed under the global context") != len(proofs) + len(examples):
            raise ValueError("Expected every theorem and closed example to have no global assumptions")
        report = run(["coqchk", "-silent", "-o", *paths, "Measurement.SA_Proofs"], work)
        if "* Axioms: <none>" not in report:
            raise ValueError("Unexpected axioms in the checked development")
        print(f"Verified {len(proofs)} general theorems and {len(examples)} closed examples.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True, help="Verify in a fresh temporary directory")
    parser.parse_args()
    rebuild()
