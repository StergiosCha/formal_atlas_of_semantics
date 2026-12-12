"""Verify the computable record properties study in a fresh temporary directory."""
import argparse
import hashlib
import re
import shlex
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EARLIER = {
    "MachineStatements": "581448b3c86ff535c3a217e3a398a92c8ff43e86f44251b5514155de3b951465",
    "MachineProofs": "bd88b0413bda60d8fb5ebb36520b5e562e4412528f212d5c8cbd0d95df6c6d01",
    "ExtensionalStatements": "d5c1a0f4d1e7fa1bc3b2b45a235fac071035605b860787626a289ed97e5603fb",
    "ExtensionalProofs": "925dcdf59809ffb5bce6dcf8a1e9bd38a8c76d38a1e28f6c8da3e26b98b89be8",
}
JOINT = {
    "Classifiers": "cfd2b2b6639163c71d117fde0e750b0f3a432d9f01bdfa720a90a1837b274634",
    "CooperJoint": "ec37bce9222268e18b8819c251a0166bb09ecbf33bb485ebb7f13a162125fdd9",
    "CooperExistence": "0a78554e51232a2d0165fe349ecb546c7d65d9893d0b239c9706676e895c018a",
    "CooperProperty": "2f8b62f005bb252edb02349aa8be18cb94676dc844193e2ce9a92b8b6ed9ebd8",
    "PropertySpaceStatements": "7bad9d01a58a2590b469d484416bbcf03371f5692960b78ab09fd160dcda3e50",
    "ComputableProperty": "87cde871b18160660fcbfc307b3b2989214a38ff484611e3953ec30e88fa34bb",
    "CooperCalculus": "e734e099e7b5d60af4c246b22f2ecc4df2a8b7732fa4f395f39bc07c8d13f7ac",
}
GENERAL = """Trees TreeMachine TreeSimulation TreeNumbering TreeLink Wire NaturalAdequacy
JointCodec CodecProofs RepresentationStatements RepresentationProofs WitnessPrograms WitnessProgramProofs
EnlargedArrow EnlargedArrowProofs FixedCalculus CalculusProofs CounterStatements CounterProofs
IntensionalIdentity CodeInspection StoredExecution StoredExecutionProofs""".split()
COMPAT = ["FragmentAt", "PayloadObstruction", "MachineObstruction"]
ATLAS = HERE.parents[2]
HISTORY = ["CooperFullFunctionSpace", "CooperLambdaStructures", "OwnerStatements", "OwnerProofs",
           "OwnerExtensionStatements", "OwnerExtensionProofs", "OwnerGraphStatements", "OwnerGraphProofs"]
GROUPS = [("ttr", "ttr", ["TTR", "TTR_Model"]), ("november", "November", ["CooperJoint"]),
          ("baseline", "Baseline", ["BaselineObstruction"]),
          ("prior", "Checkpoint", HISTORY + list(EARLIER)), ("joint", "Programmable", list(JOINT)),
          ("general", "General", GENERAL), ("compat", "TreeCompat", COMPAT),
          ("family", "Family", ["FamilyUse", "FamilyUseProofs"])]
FLAGS = [tok for folder, namespace, _ in GROUPS for tok in ["-Q", folder, namespace]]
DECL = re.compile(r"^[ \t]*(?:(?:Local|Global) )?(Theorem|Lemma|Example|Corollary|Definition)\s+(\w+)", re.M)


CITED = {
    "CooperFullFunctionSpace": ["no_full_function_space", "property_type_and_all_functions"],
    "CooperLambdaStructures": ["atom_to_atom_presented", "successor_not_presented"],
    "OwnerProofs": ["owner_characterization", "proposed_witness_examples", "richer_records_agree"],
    "OwnerExtensionProofs": ["old_dog_owner_impossible", "finite_witness"],
    "OwnerGraphProofs": ["graph_execution"],
    "ComputableProperty": ["strict_limit"],
}


def run(cmd, wd):
    print("$", shlex.join(cmd), flush=True)
    subprocess.run(cmd, cwd=wd, check=True)


def check(work):
    sources = {"ttr": ATLAS / "atlas/ttr", "november": HERE.parent / "COOPER_JOINT_MODEL_2026-11-27"}
    pins_by_group = {"prior": EARLIER, "joint": JOINT}
    for folder, namespace, modules in GROUPS:
        (work / folder).mkdir()
        src = sources.get(folder, HERE / folder)
        pins = pins_by_group.get(folder, {})
        for m in modules:
            f = m + ".v"
            data = (src / f).read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            if m in pins and digest != pins[m]:
                raise ValueError(f"Dependency hash mismatch for {namespace}.{m}")
            (work / folder / f).write_bytes(data)
            print(digest, f, namespace + "." + m, flush=True)

    # The compatibility proof is for precisely the previous specification with
    # its application operations generalized. Check the source text as well as
    # the Rocq equivalence theorem in FragmentAt.v.
    def signature(file, start, end):
        txt = file.read_text()
        return txt[txt.index(start):txt.index(end)].strip()

    old = signature(work / "joint" / "CooperExistence.v", "Record Fragment", "Lemma universes_all_objects")
    generalized = old.replace("Record Fragment (F:",
        "Record FragmentAt (ap:fn->obj->option obj) (aps:obj->list obj->option obj) (F:")
    generalized = generalized.replace("apply_name", "ap").replace("apply_many", "aps")
    if generalized != signature(work / "compat" / "FragmentAt.v", "Record FragmentAt", "Theorem recovers_november"):
        raise ValueError("The abstract application signature differs from the pinned model.")

    audit = []
    modules_for_kernel = []
    for folder, namespace, modules in GROUPS:
        for module in modules:
            file = Path(folder) / (module + ".v")
            run(["coqc", "-q", *FLAGS, str(file)], work)
            qual = namespace + "." + module
            modules_for_kernel.append(qual)
            if folder in sources or (folder == "prior" and module in EARLIER):
                continue
            audit.append("Require " + qual + ".")
            if folder in {"prior", "joint"}:
                for name in CITED.get(module, []):
                    ref = qual + "." + name
                    audit.extend(["Check " + ref + ".", "Print Assumptions " + ref + "."])
                continue
            if module == "FragmentAt":
                ref = qual + ".Signature.recovers_november"
                audit.extend(["Check " + ref + ".", "Print Assumptions " + ref + "."])
                continue
            for kind, name in DECL.findall((work / file).read_text()):
                ref = qual + "." + name
                if kind != "Definition":
                    audit.extend(["Check " + ref + ".", "Print Assumptions " + ref + "."])
                elif name.endswith(("_statement", "_claim")):
                    audit.append("Print " + ref + ".")
    (work / "Audit.v").write_text("\n".join(audit) + "\n")
    run(["coqc", "-q", *FLAGS, "Audit.v"], work)
    run(["coqchk", "-silent", "-o", *FLAGS, *modules_for_kernel], work)
    print("Independent kernel check passed on every module.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", required=True, action="store_true")
    parser.parse_args()
    with TemporaryDirectory(prefix="cooper-fixed-order-check-") as tmp:
        work = Path(tmp)
        run(["coqc", "--version"], work)
        check(work)


if __name__ == "__main__":
    main()
