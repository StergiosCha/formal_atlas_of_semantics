# When only licenses a downward inference

Formal Atlas of Semantics · Stergios Chatzikyriakidis

The study separates the contribution of presuppositions from the choice of contextual alternatives in inferences with only. Bridges to focus semantics and generalized quantifiers expose conditions that must remain fixed.

## Sources

- Wagner (2006), Association by Movement: Evidence from NPI-Licensing

## Inference depends on alternatives

The scope theorem requires entailed alternatives to remain entailed after strengthening. Holding the same contextual alternative set fixed also validates a restrictor inference, so the distinction depends on how alternatives vary.

- [Scope inference under preservation of entailed alternatives](AssociationProofs.v) (`scope_sde`)
- [Fixed contextual alternatives validate restrictor inference](AssociationProofs.v) (`restrictor_fixed_C`)
- [Entailment-based only compared with the focus core](AssociationProofs.v) (`focus_bridge`)

## Scope and source choices

The focus bridge compares entailment-based exclusion with the core's stronger equality condition. This is a semantic fragment of the author manuscript, not a derivation of movement, islands, or all NPI licensing.

- [Entailment-based only compared with the focus core](AssociationProofs.v) (`focus_bridge`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
