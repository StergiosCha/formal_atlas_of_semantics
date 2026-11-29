# Formal Atlas of Semantics

What must be made explicit, assumed, or added to mechanize a semantic theory—and
what changes when different choices are made?

Formal Atlas connects a **230-source survey** with Coq implementations,
source-to-code audits, checked comparisons and countermodels. It records both
what an encoding establishes and which additional commitments affect its results.

[Explore the atlas](https://salmon-meadow-0d05c8710.5.azurestaticapps.net) ·
[Read the evidence](atlas_data/ATLAS.md) ·
[Source registry](atlas_data/SOURCE_REGISTRY.md) ·
[Propose a change](CONTRIBUTING.md)

Two axes keep the survey separate from implementation progress:

- **P0–P5: intrinsic formality**, from discursive prose to a machine-checked
  source. See the [frozen rubric](atlas_data/FORMALITY_RUBRIC.md).
- **F0–F5: project evidence**, from surveyed, sourced and designed through
  piloted, formalized and verified/connected. These are pipeline labels, not
  grades of a theory's truth or importance.

Checked proofs concern explicitly scoped encodings; whole-source fidelity needs
separate review. No accepted source-level reviews are currently registered.
See [Reading the atlas responsibly](atlas_data/READING_THE_ATLAS.md).

## Proof assistants and tutorials

The Atlas is developed in Rocq. Visitors can edit and check their own copies of the two tutorials in Lean and Agda. The homepage links to all three editors. The Rocq workspace also offers explanations of selected code with a visitor’s OpenRouter key. The app already offers [beta tutorials](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/#/tutorials), including a walkthrough of witnesses and exercises with countermodels. Stergios Chatzikyriakidis’s [2017 Oslo Coq course](https://github.com/StergiosCha/CoqNL/tree/cb1c929ac45d4b447de66b6a8bc90d5da06c6c9c) includes slides, code and exercises. The [first tutorial](atlas_data/site/research/three-assistants/index.html) compares two examples across the three assistants: inferring that Eleni left from “Every student left,” and the distribution reading of Greek double *ke*. The [Lean package](lean/README.md) contains the definitions and proofs used in these examples. The [historical account](docs/proof-assistants-and-linguistics.md) places this work in the context of earlier uses of proof assistants in linguistics.

## Selected checked results

| Case study | What the encoding establishes | Evidence |
| --- | --- | --- |
| TTR's model layer | Inhabited component types need not have an inhabited meet: their witnesses can differ. | [Countermodels and source audit](atlas_data/audits/ttr_comparison.md#what-changed-in-ttr) |
| TTR → MTT comparison | A fixed-model translation preserves the selected inhabitation reading, while its subject projection loses witness information and has no inverse. This is not framework equivalence. | [Translation](atlas/ttr/TTR_vs_MTT.v) |
| Witness comparison contract | Independent packages can be rejoined without changing them exactly when their witnesses align. Two admissible models agree on atomic inhabitation but disagree on meet inhabitation. Model transport needs explicit compatibility conditions. | [Coq contract](atlas/ttr/Witness_Contract.v), [scope and source notes](atlas_data/audits/witness_contract_2026_09_25.md) |
| Typed DTS resolution | Substitution preserves typing; resolution has soundness and bounded completeness guarantees for the implemented projection-context fragment. | [Resolution calculus](atlas/mtt_ranta/DTS_Resolution.v), [scope and source audit](atlas_data/audits/revision_2026_09_13.md) |
| Heim's accommodation policies | Local/global repair can differ in truth conditions and subsequent anaphoric accessibility. Preserving worlds and preserving assignments impose distinct proxy permissions. No default policy is selected. | [Policy comparison](atlas_data/campaigns/heim_1982_policy_results.md) |
| Montague/Kratzer modal clauses | Particular encoded clauses agree by unfolding definitions; the deep embedding also checks T, 4 and 5 for its universal-world necessity operator. | [Shallow clauses](shallow/kratzer2.v), [deep modal proofs](deep/kratzer_deep2.v) |

The [Heim implementation](atlas_data/campaigns/heim_1982_results.md) and
[integration report](atlas_data/campaigns/heim_1982_integration_results.md)
connect file changes, operator binding, modal tests and proxy transitions.
The [claim-level comparison](atlas_data/campaigns/claim_comparison_2026_09_13.md)
separates source-linked fragments, illustrative models and uncovered claims in
the Derrida, Austin, Horn, Grice and Tarski pilots. It does not establish a
formality-tier gradient. More campaigns and correction history are indexed in
the [reading guide](atlas_data/READING_THE_ATLAS.md#campaigns-and-correction-history).

Each proof record on the site includes **Read the actual Coq source and proofs**.
Named declarations link to the full `.v` source with line navigation, recorded
assumption audits and a download. This reader works without the LLM backend;
it displays repository code, not generated proof summaries.
Choose **Edit and run in Coq** to open a private editable copy, download a review
patch, or ask an unverified explanation of selected code. Users enter their own
OpenRouter key in the page; the app does not save it. No shared LLM key is needed.
Live proof execution uses the dedicated Linux worker with a matching library
and per-request isolation. Coq needs no API key. The old Container Apps host
cannot provide the required isolation and is no longer the default backend.
See [workspace setup and deployment limits](tool/WORKSPACE.md).

Theory comparisons use [scoped evidence profiles](atlas_data/COMPARISON_METHOD.md),
not a theoretical similarity score. Each states its fragment, observations,
representation choices, named evidence and outstanding translation obligations.
The old ordinal means are retained only as history; map spacing is editorial.

## Development and review

The [TTR, MTT and Montague comparison](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/research/ttr-mtt-montague/index.html) starts with counting books and farmers, and continues through belief, modality, adjectives and dependent event types. Each section links to the source passages and the accompanying [Rocq development](research/ttr-mtt-montague/).

[Greek double *ke*](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/#/research/greek-double-ke) presents Chatzikyriakidis and Spathas’s AMGL36 analysis. Five [Rocq results](research/greek-double-ke/DoubleAdditive.v) give the entailment from double additivity to distribution and the conditions for the converse, with a separate discussion of Homer and Herodotus.

The app has a separate [Montague research area](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/#/research).
It publishes the PTQ, workbench and legacy packages below with exact Coq source, theorem
navigation, assumption checkpoints and revision-pinned documentation. This does
not change existing atlas assessments, comparison edges or aggregate counts.
The research modules are read-only in the browser and downloadable; their
separate namespaces are not yet installed in the public live Coq worker.
The existing live atlas workspace and its library contract are unchanged.

The separate [Gallin section](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/#/research/gallin)
adds 26 modules, 225 proved statements and 52 rejected negative fixtures.
It covers PTQ interpretation preservation, correspondence over specified Ty2
model classes, and forward proof translation for every derivation of the
implemented locally indexed untensed IL calculus, including assumptions.
Proof-producing Definitions have their own recorded audits and source links.
See the [full proof-translation report](deep/montague_gallin/FULL_PROOF_TRANSLATION.md)
for the exact scope. Reverse proof equivalence, the description extension and
Henkin completeness are not claimed. CI reruns this package's isolated checker
before deployment; independent source review remains pending.

The new [source-first PTQ reconstruction](deep/montague_ptq/README.md) has
all typed S1-S17 analysis-rule families, a recursive T1-T17 translation and
a checked correspondence with an independent tree interpretation. Its model
conditions follow the primary paper, including all nine semantic postulate
families and their proved object-formula correspondence. Named IL translation,
surface operations, an example catalogue and source truth-condition reductions
are checked; admissible models supply the nonreferential and temperature
counterexamples. The [finishing report](deep/montague_ptq/FINISHING_REPORT.md)
records 443 proved statements, all 26 original analysis/formula correspondences,
and the exact editorial fresh-name procedure. An [all-tree source audit](deep/montague_ptq/SOURCE_DISCREPANCY.md)
proves that two printed examples are ungenerated by the literal surface rules.
A [separately labelled surface amendment](deep/montague_ptq/SURFACE_AMENDMENT.md)
restores all 20 registered strings and their 26 analysis/formula certificates,
with all-tree proofs that only verb forms change and realization failure is
preserved. A [reading audit](deep/montague_ptq/READING_CLASSIFICATION.md)
proves the old two-candidate belief entry incomplete and supplies a revised
27-reading registry. All 2,073 discovered trees are classified by Coq into
that registry. All-tree redundant-renaming normalization and local inverse
binding proofs are now checked. Whole-search completeness, and hence
unrestricted exhaustive reading
classification, remains unproved.
[Source mapping and remaining full-paper obligations](deep/montague_ptq/SOURCE_MAP.md)
distinguish this from the earlier, source-divergent legacy encoding and its
valid code-to-code preservation results. Publication is a research checkpoint,
not independent source-review approval.

Development is LLM-assisted. Coq checks proof artifacts; source comparisons
record passages, scope, assumptions and reviewer provenance where available.
Assistant source reading and multiple agent passes are not independent human
semantic review. The [review registry](atlas_data/paper_outcome_reviews.json)
tracks accepted source-level assessments separately from file assessments.

The [verification workflow](.github/workflows/verify.yml) compiles the project,
kernel-rechecks the atlas layer and checks recorded statements and assumptions.
Its admission-free gate applies to `atlas/`, not the entire repository: legacy
material retains admissions and parameters, visible in the records. A green
check is not maintainer approval or a certificate of source fidelity.

## Repository map

| Path | Role |
| --- | --- |
| `atlas/` | Later implementations, translations, countermodels and bounded pilots. |
| `atlas_data/` | Survey, source assessments, claim/evidence records, audits, campaigns and reporting tests. |
| `atlas_data/site/` | Site template, generated static atlas and rendering tests. |
| `shallow/`, `deep/` | Original paper's two Montague/Kratzer experiments. |
| `extras/`, `ttr_mtt/` | Earlier implementations and pilots retained as research history and reusable material. Consult their records for status. |
| `tool/` | Optional checker service and LLM workbench tooling; see its [README](tool/README.md). |
| `tools/` | Local build/watch helper scripts. |

## Reproduce the checks

The tested toolchain is **Coq 8.20.1** (the project retains Coq naming; the
proof assistant is now known as Rocq). CI uses `coqorg/coq:8.20.1`.
With that version on your path, build from the repository root:

```bash
coqc --version
coq_makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq
```

The separate generated makefile avoids the historical machine-local
`Makefile.conf`. For just the paper experiments, use the same generated makefile
and its dependency-aware targets:

```bash
make -f Makefile.coq shallow/PTQ.vo shallow/kratzer2.vo
make -f Makefile.coq deep/kratzer_deep2.vo deep/theorems_deep_PTQ.vo
```

Reporting checks require Python 3 (with `fastapi` and `uvicorn`) and Node.js,
but not the source PDFs. One script runs the same checks as CI:

```bash
bash tools/run_checks.sh
```

Both the site and consolidated evidence now rebuild without external PDFs.
The [source registry](atlas_data/SOURCE_REGISTRY.md) covers all 230 survey entries
and pins 138 artifacts. Candidate matches are distinguished from documented
identity, consultation and design links. Bibliographic metadata remains incomplete.
Published low-tier levels are explicitly retained from a historical baseline
pending migration review; 104 documented-only differences are diagnostic, not
automatic downgrades. Optional local hash checks never change those levels.
See [reproducibility limits](atlas_data/READING_THE_ATLAS.md#reproducibility-and-source-access)
and [CONTRIBUTING.md](CONTRIBUTING.md). Do not upload copyrighted source PDFs.

## Original paper companion

The new [Montague proof-theory workbench](deep/montague_core/README.md)
separates explicit C and selected Ty2 calculi from their model interpretations,
with constructive/classical variants, conditional soundness, executable finite
world models and an interpretation-preserving core embedding. A specified
[world-only IL translation](deep/montague_core/IL_SPEC.md) also preserves
implicit-index evaluation in explicit-world Ty2, with binding and rigidity
regressions. A separate [actual legacy IL bridge](deep/montague_legacy/README.md)
covers all old IL constructors in a Prop-valued explicit world/time target,
with its legacy parameters separately audited. A new
[guarded observation bridge](deep/montague_legacy/OBSERVATION_SPEC.md) relates
the Prop and Boolean target evaluators on certified world-only expressions,
with paired inferences, witnesses and countermodels. It is not equivalence
of their unrestricted model classes. The core's
[model contract](deep/montague_core/MODEL_SPEC.md) records the precise premises.
It has a separate kernel and assumption check and is published in the separate
research area, not the assessed atlas index. It does not establish full Montague or
Henkin adequacy.

This repository also accompanies *Revisiting formal semantics using proof
assistants* (Stergios Chatzikyriakidis). Its case study compares shallow and
deep embeddings of Montague's Intensional Logic and Kratzer's conversational
backgrounds.

| Experiment | Files and scope |
| --- | --- |
| A — shallow | [MontagueFragment.v](shallow/MontagueFragment.v): extensional, intensional and world–time fragments. [PTQ.v](shallow/PTQ.v): analysis trees with shallow denotations. [kratzer2.v](shallow/kratzer2.v): conversational backgrounds and modal-clause comparisons. |
| B — deep | [PTQ_deep2.v](deep/PTQ_deep2.v): typed IL syntax and interpretation, including a temperature-puzzle non-entailment result under stated model hypotheses. [kratzer_deep2.v](deep/kratzer_deep2.v): modal clauses over deep IL denotations. [theorems_deep_PTQ.v](deep/theorems_deep_PTQ.v): further metatheorems. |

## Contributing

Open a Coq file in GitHub's browser editor and propose a pull request for
maintainer review. The deployed atlas is read-only; editing it does not submit
or publish a proposal. [CONTRIBUTING.md](CONTRIBUTING.md) explains browser edits,
local checks, source-review requirements and the limits of approval enforcement.

## Citation and license

Until a versioned archive is assigned, cite *Formal Atlas of Semantics*, Stergios
Chatzikyriakidis, with the [repository URL](https://github.com/StergiosCha/formal_atlas_of_semantics)
and the exact commit you used. The accompanying paper, *Revisiting formal
semantics using proof assistants*, is in progress.

The atlas is described in the following paper; please cite it when you use the
atlas in your work:

> Stergios Chatzikyriakidis and Aarne Talman. 2026. *Formalizing Formal
> Semantics: The Formal Atlas*. arXiv:2611.19509.
> https://arxiv.org/abs/2611.19509

```bibtex
@misc{chatzikyriakidis2026formalizingformalsemanticsformal,
  title={Formalizing Formal Semantics: The Formal Atlas},
  author={Stergios Chatzikyriakidis and Aarne Talman},
  year={2026},
  eprint={2611.19509},
  archivePrefix={arXiv},
  primaryClass={cs.CL},
  url={https://arxiv.org/abs/2611.19509}
}
```

[CITATION.cff](CITATION.cff) supplies machine-readable metadata.
[Release preparation](RELEASING.md) and the
[independent-review packages](atlas_data/audits/INDEPENDENT_REVIEW_PACKAGES.md)
keep an archived release, actual reviewer approval and checked code separate.

MIT, see [LICENSE](LICENSE). External source publications retain their own rights.
