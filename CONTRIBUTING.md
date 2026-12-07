# Propose changes for review

The published atlas and its recorded proofs remain read-only. The new
[live workspace](tool/WORKSPACE.md) edits a private copy and can download a review
patch; it does not provide a submission inbox or change the published library.
GitHub provides the
browser-editing and pull-request workflow for proposing changes to the maintainer.

## Build on the existing formalisation

Maintain a reusable core for each semantic framework. Import that core in a paper
module and use its definitions and theorems directly. If the paper extends
an earlier paper, import that development too. Put a missing shared construction
in a reusable module over the core. Keep the paper’s lexical entries, assumptions
and predictions in the paper module so later analyses can import them.

For MTT, start with `mtt_ranta.MTT`, which provides quantifiers, coercion-based
predicate lifting and dependent packages. For work in Cooper’s TTR, build on the
existing labelled records, paths and model-relative typing judgment. The same
dependency rule applies to the other frameworks. [MTT](atlas/mtt_ranta/MTT.v) ·
[TTR](atlas/ttr/TTR.v) · [TTR models](atlas/ttr/TTR_Model.v)

Put cross-theory results in a comparison module that imports both analyses.
Compile each analysis with its own dependencies first, then compile the comparison.
In the proposal, name the declarations reused and identify what the paper adds.

### Where existing developments can share more

An import review on 7 December 2026 used `coqdep -f _CoqProject` on the 103
modules listed in the main build at revision `138893ed`. The separately built
research packages have their own dependency graphs.

- **MTT counting.** Use `MTT.inter_cn` for the restricted noun type and
  `Numerals_IC.three` for the count under a chosen identity criterion. The
  Sutton comparison now uses both. Two legacy teaching files, `extras/MTTbase.v`
  and `extras/MTT_base.v`, are byte-identical. Both historical paths can point
  learners to the same current MTT entry point. [MTT core](atlas/mtt_ranta/MTT.v) ·
  [Numerals](atlas/mtt_ranta/Numerals_IC.v) · [Worked analysis](research/extensions/sutton/DisplayMTT.v)
- **Montague.** `extras/Montague.v` and `shallow/MontagueFragment.v` are also
  byte-identical. Distinguish this teaching fragment from the PTQ development
  in file descriptions. For a comparison of quantified sentences, the existing
  bridge already imports `montague.PTQ` and `mtt_ranta.MTT` and applies each
  theory’s quantifiers. [PTQ–MTT proofs](atlas/montague/PTQ_vs_MTT.v)
- **Heim.** Five main-build modules import `Heim1982_Examples`. For example,
  the indexed account uses `donkey_sentence` and `donkey_truth_conditions`
  to compare the dynamic and indexed readings. Those shared declarations are
  candidates for a reusable module that the examples and the comparison can
  both import. [Indexed comparison](atlas/dynamic/Heim1982_Indexed.v)
- **Bayesian semantics.** Three main-build modules already import `RSA`.
  `Pragmatic_Anaphora` uses the shared `normalize` function with its own prior.
  New studies with the same normalization assumptions can follow that example.
  [RSA](atlas/probabilistic/RSA.v) · [Anaphora](atlas/probabilistic/Pragmatic_Anaphora.v)

## Browser workflow

1. Sign in to GitHub and open the relevant file in
   [the repository](https://github.com/StergiosCha/formal_atlas_of_semantics).
   Implementations are in `atlas/`, `shallow/`, `deep/`, `extras/` and `ttr_mtt/`.
2. Use **Edit this file** (the pencil). If you lack write access, GitHub may offer
   to fork the repository. Otherwise create a fork first. Make a proposal branch;
   do not commit directly to `main`.
3. Commit your changes on that branch and open a pull request targeting this
   repository's `main`. Explain the source passages, encoded claims, limitations,
   and any changes to definitions or assumptions. Link related atlas records.
4. Request review from `StergiosCha` where GitHub permissions allow it. The
   maintainer can inspect the diff, discuss revisions, and approve or reject it.
   Notifications depend on their GitHub notification settings; this is not an
   automatic email attachment or a submission through the atlas webpage.
5. Wait for review and checks. Approval does not itself deploy the site: merging
   into `main` triggers Coq and reporting checks before production upload.
   Same-repository pull requests may get verified previews; fork proposals run
   checks without deployment credentials. Preview availability depends on the
   configured Azure credentials. Uploads are serialized per target.

GitHub's editor does not compile Coq. The existing `verify` workflow runs on pull
requests and checks compilation, kernel checking, mechanical records and atlas
invariants. Read its actual result; neither opening a PR nor receiving a green
build establishes source fidelity. Some contributors will need a local Coq
environment to regenerate the corresponding evidence before checks can pass.

## Approval is a policy until enforced

This guide asks contributors to use pull requests and wait for maintainer
approval. It does **not** prove that branch protection is enabled or prevent
people with sufficient permissions from pushing or merging. Requiring approval
from this specific maintainer needs repository rules/protected branches,
appropriate code-owner review settings and control of bypass permissions.
No permissions or branch rules were changed in this documentation update.

## Local checks and generated evidence

Use the Coq version required by `.github/workflows/verify.yml` for matching
mechanical records (currently 8.20.1). Build using the README instructions.
For changed Coq files, rerun the relevant mechanical verification, inspect its
assumptions and regenerate fingerprints as described in `atlas_data/verify.py`.
Do not silently accept a changed record solely to make CI green.

For reporting/UI changes, run the same checks as CI:

```bash
bash tools/run_checks.sh
```

The script rebuilds the source registry, consolidated evidence and site, runs
the Python and Node tests, and fails if `atlas.json` or `ATLAS.md` are stale.
Add `--editor` if you changed `tool/editor`.

The [source registry](atlas_data/SOURCE_REGISTRY.md) makes these rebuilds
independent of external PDF availability. F0–F2 retain a labelled historical
baseline pending migration review; candidate matches do not certify identity.
Use `python3 atlas_data/source_registry.py --corpus /absolute/path/to/papers`
for optional local byte verification, separately from identity and consultation.
Edit `atlas_data/site/template.html`, not only generated `index.html`.

## Protect research provenance

- Keep the frozen survey, addendum and `formality.json` unchanged. Propose any
  methodological revision separately rather than silently regrading a source.
- Preserve historical records and manifests. Record changed scope and evidence
  explicitly; a bounded pilot is not an implementation of an entire book.
- Follow [the source-outcome policy](atlas_data/OUTCOME_POLICY.md) when proposing
  a paper verdict. A file opinion, edge or successful proof is not enough.
- Do not upload external source PDFs, credentials, machine-specific configuration
  or compiled Coq artifacts. Cite sources and include permitted excerpts only.

The deployment workflow requires the Coq and reporting/provenance jobs to pass
before upload. These checks cover structure and encoded claims; source fidelity
and authentic independent review remain human/research work.
