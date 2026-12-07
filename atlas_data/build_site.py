#!/usr/bin/env python3
"""Build atlas/site/index.html from atlas.json (or papers.json alone when no
file records exist yet) by injecting the data into site/template.html.

site/assets/ is vendored in the repo so the build works standalone; when the
brand handoff folder is present alongside, it is re-synced first so a re-theme
propagates without a manual copy."""
import json, os, re, sys, shutil, datetime
from source_registry import load_registry, report as registry_report
from proof_sources import bundle_lean_sources, bundle_reader_files, bundle_sources, library_fingerprint
from research import bundle_research
from tutorial import build_tutorial
from paper_search import build_paper_index
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.join(HERE, "site")
BRAND = os.path.join(os.path.dirname(HERE), "handoff", "assets")

REGIONS = [
    ("model", "Model-theoretic core", ["Foundational Logic & Semantics", "Quantification Theory", "Plurality and Mereology", "Modality and Conditionals", "Focus and Alternatives", "Degree Semantics and Comparison", "Tense and Aspect", "Event Semantics Extensions", "Information Structure", "Vagueness and Gradability", "Hyperintensionality"]),
    ("dynamic", "Dynamic & discourse", ["Dynamic Semantics Foundations", "Presupposition Theory", "Discourse and Coherence"]),
    ("mtt", "Type-theoretic (MTT & TTR)", ["Modern Type Theory for Semantics"]),
    ("typelogical", "Type-logical & categorical", ["Categorical Grammar and Linear Logic Approaches", "Distributional and Vector Semantics"]),
    ("inquisitive", "Questions & inquisitive", ["Questions and Inquisitive Semantics"]),
    ("probabilistic", "Probabilistic, computational & experimental", ["Computational and Probabilistic Approaches", "Experimental Semantics", "Game-Theoretic and Optimality-Theoretic Approaches"]),
    ("pragmatics", "Pragmatics & lexical semantics", ["Pragmatics and Implicature", "Polysemy and Lexical Semantics"]),
    ("cognitive", "Situation & cognitive semantics", ["Situation Semantics", "Cognitive Semantics Foundations", "Mental Spaces and Blending", "Construction Grammar", "Embodiment and Simulation", "Affect and Embodied Meaning"]),
    ("crossling", "Cross-linguistic & historical", ["Cross-linguistic Semantics", "Cross-linguistic Typology and Variation", "Semantic Change and Historical Semantics"]),
    ("philosophical", "Philosophical, social & non-classical", ["Phenomenological and Hermeneutic Approaches", "Deconstructionist Approaches", "Ordinary Language Philosophy", "Dialogical and Interactive Approaches", "Evolutionary and Emergent Approaches", "Indigenous and Non-Western Perspectives", "Postcolonial and Critical Approaches", "Creative and Artistic Meaning", "Quantum and Non-Classical Approaches"]),
]
TOPIC_TO_REGION = {t: key for key, _, topics in REGIONS for t in topics}

# free-text region strings from the audit records -> region key
FILE_REGION_RULES = [
    (r"ttr|type-theoretic|mtt", "mtt"), (r"dynamic|file change|presupposition", "dynamic"),
    (r"inquisitive", "inquisitive"), (r"probabil", "probabilistic"), (r"type-logical|categorical|lambek", "typelogical"),
    (r"boundary|cognitive|prototype", "cognitive"), (r"model-theoretic|modality|quantif|mereolog|focus|aspect|tense|proto-role|polydefinite", "model"),
]


def file_region(rec, papers):
    r = (rec.get("region") or "").lower()
    for pat, key in FILE_REGION_RULES:
        if re.search(pat, r):
            return key
    for p in papers:  # fall back to the region of a paper that lists this file
        if rec.get("file") in p.get("coq_files", []):
            return p["region"]
    return "model"


def sync_assets():
    """Refresh site/assets from the brand handoff, if it is checked out here."""
    if not os.path.isdir(BRAND):
        return 0
    n = 0
    for sub in ("svg", "favicon"):
        src, dst = os.path.join(BRAND, sub), os.path.join(SITE, "assets", sub)
        if not os.path.isdir(src):
            continue
        os.makedirs(dst, exist_ok=True)
        for f in sorted(os.listdir(src)):
            if f.startswith("."):
                continue
            shutil.copy2(os.path.join(src, f), os.path.join(dst, f))
            n += 1
    fav = os.path.join(BRAND, "svg", "favicon.svg")
    if os.path.exists(fav):
        shutil.copy2(fav, os.path.join(SITE, "assets", "favicon.svg"))
    return n


def main():
    atlas_path = os.path.join(HERE, "atlas.json")
    if os.path.exists(atlas_path):
        atlas = json.load(open(atlas_path))
        files, papers, stats = atlas["files"], atlas["papers"], atlas["stats"]
        edges = atlas.get("edges", [])
    else:
        files, stats, edges = [], {}, []
        papers = json.load(open(os.path.join(HERE, "papers.json")))
    for p in papers:
        p["region"] = TOPIC_TO_REGION.get(p["topic"], "philosophical")
    descriptions = json.loads((Path(HERE) / "implementation_descriptions.json").read_text())
    slim_files = []
    for r in files:
        v = r.get("_verify") or {}
        slim_files.append({
            "file": r.get("file"), "key": r.get("_key"), "region": file_region(r, papers), "summary": r.get("summary"),
            "description": descriptions.get(r.get("_key")),
            "sources": r.get("sources", []), "counts": r.get("counts", {}), "compiles": r.get("compiles"),
            "faithfulness": r.get("faithfulness", {}), "determination": r.get("determination"),
            "determination_rationale": r.get("determination_rationale"), "artifact_classes": r.get("artifact_classes", []),
            "assessment_status": r.get("assessment_status"),
            "definitions_mapped": r.get("definitions_mapped", []), "theorems": r.get("theorems", []),
            "duplicate_of": r.get("duplicate_of"), "source_gap": r.get("source_gap"), "notes": r.get("notes"),
            "final": r.get("_final", {}), "verify": {"agrees": v.get("agrees"), "disputes": v.get("disputes", []), "confidence": v.get("confidence")} if v else None,
            "mech": r.get("_mech"), "probe": r.get("_probe"), "counts_claimed": r.get("counts_claimed"),
        })
    data = {"generated": datetime.date.today().isoformat(), "regions": [{"key": k, "name": n} for k, n, _ in REGIONS],
            "papers": papers, "files": slim_files, "stats": stats, "edges": edges,
            "claim_comparison": atlas.get("claim_comparison") if os.path.exists(atlas_path) else None}
    if os.path.exists(atlas_path):
        registry = load_registry(papers)
        data["source_registry"] = {
            "summary": registry_report(registry, papers),
            "sources": registry["sources"], "artifacts": registry["artifacts"],
            "supplementary_sources": registry["supplementary_sources"],
        }
    tpl = open(os.path.join(SITE, "template.html")).read()
    revision = os.environ.get("GITHUB_SHA", "")
    revision = revision if re.fullmatch(r"[a-f0-9]{40}", revision) else "working copy"
    data["revision"] = revision
    data["proof_sources"] = bundle_sources(slim_files, os.path.dirname(HERE))
    known_files = {source["path"] for source in data["proof_sources"].values()}
    for paper in papers:
        paper["coq_present"] = [path for path in paper.get("coq_files", []) if path in known_files]
    data["workspace_library_sha256"] = library_fingerprint(data["proof_sources"])
    # Independently audited research is neither an atlas assessment nor a
    # change to the deployed live worker's library contract.
    data["research"] = bundle_research(os.path.dirname(HERE))
    indexed_paths = known_files | {s["path"] for s in data["research"]["sources"].values()}
    data["reader_files"] = bundle_reader_files(Path(HERE).parent, indexed_paths)
    data["reader_files"].update(bundle_lean_sources(Path(HERE).parent))
    build_tutorial(Path(HERE).parent, data["reader_files"])
    extension_dir = Path(HERE).parent / "research/extensions"
    data["extension_studies"] = json.loads((extension_dir / "studies.json").read_text())
    data["source_editions"] = json.loads((extension_dir / "source-editions.json").read_text())
    for study in data["extension_studies"]:
        for foundation in study.get("foundations", []):
            path = foundation["path"]
            if path not in indexed_paths and path not in data["reader_files"]:
                raise ValueError(f"Missing foundation in {study['id']}: {path}")
        for path in study["files"]:
            if path not in data["reader_files"]:
                raise ValueError(f"Missing file in {study['id']}: {path}")
        if "verification" in study:
            log_path = extension_dir / study["verification"]
            audit_lines = log_path.read_text().splitlines()
            for path in study["files"]:
                source = data["reader_files"][path]
                if not any(source["sha256"] in line.split() and Path(path).name in line.split()
                           for line in audit_lines):
                    raise ValueError(f"Verification log does not identify the current source: {path}")
                source["verification_log"] = log_path.relative_to(extension_dir.parent.parent).as_posix()
        for result in study.get("results", []):
            path = result["file"]
            if path not in study["files"]:
                raise ValueError(f"Unlisted result file in {study['id']}: {path}")
            matches = [d for d in data["reader_files"][path]["declarations"]
                       if d["qualified"] == result["name"]]
            if len(matches) != 1:
                raise ValueError(f"Expected one declaration for {path}: {result['name']}")
            result["line"] = matches[0]["line"]
        if study.get("notes") and not (extension_dir / study["notes"]).is_file():
            raise ValueError(f"Missing notes for {study['id']}")
    data["paper_index"] = build_paper_index(data, Path(HERE).parent)
    greek_path = "research/greek-double-ke/DoubleAdditive.v"
    greek_source = data["reader_files"][greek_path]
    lean_path = "lean/FormalAtlas/Greek/DoubleAdditive.lean"
    lean_source = data["reader_files"][lean_path]
    data["greek_double_ke"] = {
        "lean_path": lean_path,
        "lean_lines": {d["name"]: d["line"] for d in lean_source["declarations"] if d["kind"] == "theorem"},
        "path": greek_path,
        "lines": {d["name"].rsplit(".", 1)[-1]: d["line"] for d in greek_source["declarations"] if d["kind"] == "theorem"},
    }
    blob = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    html = tpl.replace("__ATLAS_DATA__", blob).replace("__GENERATED__", data["generated"]).replace("__REVISION__", revision)
    out = os.path.join(SITE, "index.html")
    open(out, "w").write(html)
    n_assets = sync_assets()
    print(f"wrote {out}: {len(papers)} papers, {len(slim_files)} file records, "
          f"{len(edges)} edges, {len(html)//1024} KB"
          + (f"; synced {n_assets} brand assets" if n_assets else ""))


if __name__ == "__main__":
    main()
