# Possibility without a stronger scale-mate

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Finite modal models separate a weak meaning without scalar strengthening from ambiguity between weak and strong meanings. Downward-entailing contexts and restricted negation reveal distinctions hidden in positive contexts.

## Sources

- Deal (2011), Modals Without Scales

## Contexts reveal semantic differences

The table theorem states when reversing entailment also reverses which alternative can be excluded. Domain restriction coincides with possibility only under an explicit nonempty-domain condition, and negation separates the interpretations.

- [Strength and scalar exclusion reverse in downward contexts](ModalsProofs.v) (`table1`)
- [Nonempty restricted universal domains compared with possibility](ModalsProofs.v) (`domain_restriction`)
- [A restricted modal language cannot express necessity](ModalsProofs.v) (`negation_scope`)

## Scope and source choices

The expressive limitation concerns a recursively defined propositional language with negation prohibited inside can. The source is the October 2010 draft. Fixed-horizon conditionals and strengthened content are explicit modeling choices, not a full account of the language.

- [A restricted modal language cannot express necessity](ModalsProofs.v) (`negation_scope`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
