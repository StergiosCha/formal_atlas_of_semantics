"""Rebuild this checkpoint in an empty directory with Rocq 8.20.1."""
from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SPECS = ["CLCoordination", "ParteeRooth", "BekkiKawazoe"]


def run(argv, cwd):
    print("$", " ".join(argv), flush=True)
    subprocess.run(argv, cwd=cwd, check=True)


def main():
    modules = SPECS
    with tempfile.TemporaryDirectory(prefix="atlas-coordination-") as tmp:
        build = Path(tmp)
        run(["coqc", "--version"], build)
        audit = []
        for name in modules:
            src = ROOT / (name + ".v")
            digest = hashlib.sha256(src.read_bytes()).hexdigest()
            print(f"{src.name}  sha256 {digest}", flush=True)
            shutil.copyfile(src, build / src.name)
            run(["coqc", "-q", src.name], build)
            audit.append(f"Require {name}.")
            contents = src.read_text()
            for decl in re.findall(r"^(?:Example|Theorem|Lemma)\s+(\w+)", contents, re.M):
                audit += [f"Check {name}.{decl}.", f"Print Assumptions {name}.{decl}."]
            for prop in re.findall(r"^Definition (\w+_statement)\b", contents, re.M):
                audit.append(f"Print {name}.{prop}.")
        run(["coqchk", "-silent", "-o", *modules], build)
        (build / "Audit.v").write_text("\n".join(audit) + "\n")
        run(["coqc", "-q", "Audit.v"], build)


if __name__ == "__main__":
    main()
