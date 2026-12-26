# From pregroup reductions to grammar rules

Formal Atlas of Semantics · Stergios Chatzikyriakidis

How can a context-free grammar recognize the same sentences as a pregroup grammar? Follow two sample sentences through the translation and see why counting distinct types can underestimate grammar size.

## Sources

- Wojciech Buszkowski and Katarzyna Moroz (2008), Pregroup Grammars and Context-free Grammars

## A grammar with the same sentences

For basic types ordered only by equality and nonempty lexical types, the pregroup grammar and the constructed G4 generate the same strings. The intermediate G3 can miss a word if a lexical type is empty. The paper treats that extension separately.

- [Why the intermediate grammar needs nonempty lexical types](PregroupCfgProofs.v) (`proposition1`)
- [Language equality and four checks against Table 1](PregroupCfgProofs.v) (`theorem1`)

## What counts toward grammar size?

The list representation of G3 has size at most 68 times the fifth power of the sum of type lengths over lexical entries. Counting each distinct type only once loses the cost of assigning the same type to many words. This bound concerns the intermediate grammar and gives no runtime guarantee.

- [A bound using lexical entries and a family sharing one type](PregroupCfgProofs.v) (`size_bound`)

## A converse with a restriction

For application grammars taking atomic arguments by forward slash, translation into pregroups preserves and reflects acceptance. A compound argument can break the converse. The preceding conversion of an arbitrary context-free grammar into an application grammar is outside this study.

- [A restricted equivalence and a compound-argument counterexample](PregroupCfgProofs.v) (`cfg_to_pg`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
