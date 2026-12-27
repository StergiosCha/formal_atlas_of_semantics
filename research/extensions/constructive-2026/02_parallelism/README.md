# Why must a shared pronoun be resolved before copying?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Can a shared pronoun refer back to the subject in one clause and to someone else in the second clause?

## Sources

- Kubota, Mineshima, Levine and Bekki (2019), Underspecification and interpretive parallelism in Dependent Type Semantics

## Resolving the shared constituent

The pronominal restrictions in Kubota et al. (2019), rules (20a–b) on page 6, motivate a unique-index condition. Copying a sentence satisfies that condition exactly when the sentence has no unresolved holes. A sound typed filling produces a well-formed sentence whose copy satisfies it.

- [Characterise safe copying](ParallelismProofs.v) (`no_unresolved_copy`)
- [Resolve a typed constituent before copying](ParallelismProofs.v) (`fill_sound`)

## A semantic difference between readings

The lifted pronoun discussion in examples (23)–(26) on page 7 motivates bound and global projections. A shared strategy stays uniform through every binary coordination tree. For two copies the available strategies are bound in both clauses or global in both clauses. A concrete model supports a mixed reading while refuting both shared readings.

- [Carry one strategy through coordination](ParallelismProofs.v) (`sharing_uniform`)
- [Classify the two shared strategies](ParallelismProofs.v) (`pair_exact`)
- [Separate a mixed reading from shared readings](ParallelismProofs.v) (`genuine_separation`)

## The represented fragment

The classification assumes exactly two projection choices. The proof represents resolution of a shared constituent directly and keeps predicate evidence in its quantified subjects. The full Hybrid TLCG derivation, indefinite scope scheduling and general normalization remain outside this fragment.

The semantic model assumes a single strategy. The syntactic check on copying and the semantic comparison are separate results.

- [Classify the two shared strategies](ParallelismProofs.v) (`pair_exact`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 02_parallelism
```

The build uses temporary directories. The [verification log](../verification/02_parallelism.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
