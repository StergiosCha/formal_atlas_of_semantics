# From discourse boxes to truth conditions

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A weakest-precondition calculus connects discourse accessibility with closed truth conditions. The study also identifies when composing boxes preserves their full update relation and when only truth conditions are preserved.

## Sources

- Muskens (1996), Combining Montague Semantics and Discourse Representation

## Accessibility and truth

The binding theorem separates the role of distinct registers from single-register update. The weakest-precondition calculus preserves the selected semantics under frame stability, while syntactic properness corresponds exactly to closedness of the resulting formula. Classical principles remain explicit premises where the Prop-valued interpretation needs them.

- [The conditions for assigning several referents at once](CdrtProofs.v) (`unselective_binding`)
- [Weakest preconditions and frame stability](CdrtProofs.v) (`wp_calculus`)
- [Accessibility corresponds to closed truth conditions](CdrtProofs.v) (`proper_boxes`)

## What the merging proof establishes

The merging proof preserves the full update relation under the paper’s proviso when we can decide whether a register is the one a given name denotes. The weaker truth comparison avoids this extra premise. Assuming excluded middle recovers both original statements, including the worked examples. The proofs leave open whether the extra premise can be removed.

- [Merging and worked examples with explicit premises](CdrtProofs.v) (`corrected`)
- [Recover the merging statement with excluded middle](CdrtProofs.v) (`merging_under_em`)
- [Recover the examples with excluded middle](CdrtProofs.v) (`examples_under_em`)

## Representation and bridge limits

The representation uses syntax for boxes and Rocq functions for lambda terms. It leaves relation arities unchecked. The comparison with the existing DRT implementation inherits classical logic and dependent functional extensionality from the dynamic predicate logic library. Page references follow the author’s version.

- [Connect discourse boxes to the existing DRT library](CdrtBridge.v) (`drt_bridge`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
