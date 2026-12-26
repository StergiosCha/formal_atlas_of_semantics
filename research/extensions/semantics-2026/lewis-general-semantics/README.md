# Meaning retains the structure that intension forgets

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Does replacing a word with a synonym preserve the structure of a meaning? Compare a lexical replacement with a compound that has the same intension.

## Sources

- Lewis (1970), General Semantics

## Structure and logical truth

The formalization separates structured meaning from intension and states conditions under which binding recovers an extensional predicate. A chosen base structure reproduces Lewis’s contrast between lexical synonym substitution and a synonymous compound.

- [Conditions for recovering an extensional predicate](LewisProofs.v) (`binders`)
- [Lexical and compound synonymy behave differently](LewisProofs.v) (`logical_truth`)

## Bridge and boundaries

An application-only translation preserves denotations while forgetting some constituent structure. Indices are reduced to worlds for this bridge. The finite model instance has an explicit function-extensionality premise, and the chosen determiner and copula entries are additions to the source presentation.

- [An application-fragment bridge to intensional logic](LewisProofs.v) (`il_bridge`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
