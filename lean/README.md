# Formal Atlas in Lean

The Lake package exports a small semantics library and the Greek double-*ke* study. After building, use `import FormalAtlas` for the package or `import FormalAtlas.Semantics` for the shared definitions. The package uses Lean’s standard distribution. [Shared definitions](FormalAtlas/Semantics.lean) · [Greek development](FormalAtlas/Greek/DoubleAdditive.lean) · [Proof assistants and linguistics](../docs/proof-assistants-and-linguistics.md)

Start with [the three-assistant tutorial](../atlas_data/site/research/three-assistants/index.html) to compare the same inference and the Greek study in Rocq, Lean and Agda. The [first Lean proof](FormalAtlas/FirstInference.lean) applies a universally quantified premise to an individual and evidence.

## Reproduce

With [elan](https://lean-lang.org/install/) installed, run the following commands from this directory. The `lean-toolchain` file selects Lean 4.36.0.

```sh
lake build
lake env leanchecker FormalAtlas.FirstInference FormalAtlas.Semantics FormalAtlas.Greek.DoubleAdditive FormalAtlas
lake env lean Audit.lean
python3 index_sources.py --check
```

The first command compiles the package. The second rechecks the compiled modules. The third compares Lean’s axiom report for the introductory inference and every Greek result below with its expected output. The fourth checks the source hashes and declaration positions used in the static reader against the Lean compiler’s index. After editing a module, rebuild and run `python3 index_sources.py` to refresh that index.

From the repository root, check the corresponding Rocq 8.20.1 development with its existing test. It runs `coqc` and `coqchk` in a temporary directory, checks the five general assumption reports, and checks the whole module’s global assumptions.

```sh
python3 -m unittest discover -s .github/tests -p 'test_greek_double_ke.py' -v
```

## What to compare

The two developments use the same short names for their results. Lean’s declarations are under `FormalAtlas.Greek.DoubleAdditive`. The finite examples are in the nested `Models` namespace. The source passage and assumptions for each result are given in the Greek study. [Rocq source](../research/greek-double-ke/DoubleAdditive.v) · [Study with slide references](../research/greek-double-ke/README.md)

| Declaration | Claim |
| --- | --- |
| `original_revised_on_defined_truth` | The two lexical entries agree when both presupposition and assertion are required. |
| `double_entails_distribution` | A defined and true double additive entails the predication of each named associate. |
| `mutual_antecedents` | The converse holds when the associates are distinct and each is available as an alternative to the other. |
| `unrestricted_nominals` | With all individuals available, distinctness suffices. |
| `individual_proposition_witness` | An eligible distinct individual supplies a distinct proposition under an explicit separation condition on the predicate’s image. |

The finite examples include a positive instance, a context with no candidate for the first associate, coincident associates with no other individual, and distinct individuals mapped to identical propositions. The comparison pairs theorem statements and examples. The question of historical change in Greek requires independent textual evidence.
