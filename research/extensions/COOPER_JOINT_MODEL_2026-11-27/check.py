"""Rebuild the two model files and audit every proof in a fresh directory."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ("CooperJoint", "CooperExistence")


def run(args, cwd):
    result = subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    print(result.stdout.rstrip(), flush=True)
    result.check_returncode()
    return result.stdout


def main():
    with tempfile.TemporaryDirectory() as tmp:
        run(["coqc", "--version"], tmp)
        proof_names = []
        for module in MODULES:
            path = ROOT / (module + ".v")
            raw = path.read_bytes()
            print(path.name, "SHA256", hashlib.sha256(raw).hexdigest(), flush=True)
            shutil.copyfile(path, Path(tmp) / path.name)
            run(["coqc", "-q", path.name], tmp)
            for name in re.findall(r"^[ \t]*(?:Theorem|Lemma|Example|Corollary)\s+(\w+)",
                                   raw.decode(), re.MULTILINE):
                proof_names.append(f"{module}.{name}")
        audit = [f"Require Import {' '.join(MODULES)}."]
        audit += ["Print CooperExistence.Fragment.", "Check CooperExistence.joint_model_exists."]
        for name in proof_names:
            audit.extend([f"Check {name}.", f"Print Assumptions {name}."])
        (Path(tmp) / "Audit.v").write_text("\n".join(audit) + "\n")
        output = run(["coqc", "-q", "Audit.v"], tmp)
        if output.splitlines().count("Closed under the global context") != len(proof_names):
            raise RuntimeError("A proof has an unexpected assumption report")
        kernel = run(["coqchk", "-silent", "-o", *MODULES], tmp)
        for marker in ("* Axioms: <none>", "type-in-type: <none>",
                       "unsafe (co)fixpoints: <none>", "positivity is assumed: <none>"):
            if marker not in kernel:
                raise RuntimeError("Kernel assurance missing: " + marker)
        print(f"{len(proof_names)} named proofs and examples closed; both modules kernel-checked.")


if __name__ == "__main__":
    main()
