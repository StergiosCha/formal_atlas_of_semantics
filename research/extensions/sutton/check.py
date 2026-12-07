"""Build each paper with its own foundations, then check their comparison."""
from pathlib import Path
import hashlib
import os
import shlex
import shutil
import subprocess
import tempfile

STUDY = Path(__file__).resolve().parent
REPO = STUDY.parents[2]


def run(argv, cwd):
    print("$", shlex.join(argv), flush=True)
    env = {k: v for k, v in os.environ.items() if k not in {"COQPATH", "ROCQPATH"}}
    proc = subprocess.run(argv, cwd=cwd, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    for line in proc.stdout.splitlines():
        print(line.rstrip())
    proc.check_returncode()
    return proc.stdout


def build(directory, inputs, flags, module):
    directory.mkdir()
    for source, relative in inputs:
        destination = directory / relative
        destination.parent.mkdir(exist_ok=True)
        shutil.copyfile(source, destination)
        print(hashlib.sha256(source.read_bytes()).hexdigest(), source.name)
        run(["coqc", "-q", *flags, relative], directory)
    report = run(["coqchk", "-silent", "-o", *flags, module], directory)
    if "* Axioms: <none>" not in report:
        raise ValueError(f"Unexpected axioms in {module}")


def main():
    with tempfile.TemporaryDirectory(prefix="atlas-sutton-") as tmp:
        root = Path(tmp)
        run(["coqc", "--version"], root)
        for side, namespace, dependencies, paper in (
            ("sutton", "ttr", ["TTR", "TTR_Model"], "SuttonTTR"),
            ("mtt", "mtt_ranta", ["MTT", "Numerals_IC"], "DisplayMTT"),
        ):
            inputs = [(REPO / "atlas" / namespace / (d + ".v"), f"{namespace}/{d}.v")
                      for d in dependencies]
            inputs.append((STUDY / (paper + ".v"), paper + ".v"))
            build(root / side, inputs, ["-Q", namespace, namespace], paper)
        flags = ["-Q", "../sutton", "", "-Q", "../mtt", ""]
        build(root / "comparison", [(STUDY / "SuttonTTRComparison.v", "SuttonTTRComparison.v")],
              flags, "SuttonTTRComparison")
        audit = root / "comparison" / "Audit.v"
        names = ["SuttonTTR.DisplayExample.display_count_changes",
                 "SuttonTTR.DisplayExample.three_damaged_copies",
                 "SuttonTTR.DisplayExample.one_work_only", "SuttonTTR.qualified_iff",
                 "DisplayMTT.insight_from_discourse", "DisplayMTT.Exhibitions.pointing_changes_truth",
                 "SuttonTTRComparison.discourse_agreement", "SuttonTTRComparison.sutton_and_mtt"]
        audit.write_text("Require SuttonTTR DisplayMTT SuttonTTRComparison.\n" +
                         "".join(f"Check {n}.\nPrint Assumptions {n}.\n" for n in names))
        result = run(["coqc", "-q", *flags, audit.name], audit.parent)
        if result.count("Closed under the global context") != len(names):
            raise ValueError("Unexpected global dependency in the study results")


if __name__ == "__main__":
    main()
