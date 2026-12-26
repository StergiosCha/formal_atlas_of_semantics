# Building a grammar without product types

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A sequence of types can stand in for a phrase when no single type meets the occurrence bound. The resulting grammar uses only the two directions of division and primitive types.

## Sources

- Mati Pentus (1997), Product-Free Lambek Calculus and Context-Free Grammars

## Why a sequence matters

The selected segment splits into contiguous nonempty pieces, each deriving its own type. The empty segment takes zero pieces. In an Atlas example, NP followed by N needs two types to respect the occurrence bound. A small computed rule list also accepts ‘John walks’ and rejects ‘walks John’.

The computed list has 36 entries. The proof makes no claim that the entries are distinct or that the grammar is minimal.

- [Sequence interpolation with occurrence bounds](PentusPFProofs.v) (`interpolation`)
- [Two necessary pieces and a 36-entry grammar](PentusPFProofs.v) (`atlas_instances`)

## From bounded proofs to a finite grammar

For the Atlas product-free calculus, short sequents suffice as premises for cuts. Each structural rewrite has total right-hand type length at most twice the type bound. With an enumerated terminal alphabet, finite lexical lists and decidable equality of primitive types, the construction lists rules generating exactly the same strings. It collects just the primitives used by the goal and lexicon.

The comparison concerns the strings that a grammar accepts. It does not assign meanings to the strings. The construction imports the word reduction lemmas from the 1993 study and proves the 1997 length argument separately.

- [Bounded cut derivations and the restricted cut rule](PentusPFProofs.v) (`cut_reduction`)
- [Language equality and exact enumeration of rewrite rules](PentusPFProofs.v) (`grammar`)
- [Check the two length conditions in Lemma 9.1](PentusPFProofs.v) (`free_group`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
