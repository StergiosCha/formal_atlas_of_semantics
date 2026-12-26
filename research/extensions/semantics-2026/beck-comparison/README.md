# Four patterns of comparison

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Three yes-or-no parameters give eight settings. The study asks which settings a fragment of comparison grammar can distinguish and how the answer fits the language table.

## Sources

- Beck, Krasikova, Fleischer, Gergel, Hofstetter, Savelsberg, Vanderelst and Villalta (2009), Crosslinguistic Variation in Comparison Constructions

## Which settings differ?

The fragment identifies four distinct licensing patterns for closed expressions without referential fillers. The result depends on a rule that uses adjective identity to model ellipsis. Allowing a referential filler exposes an additional distinction.

- [Four patterns for the restricted expressions](ComparisonProofs.v) (`dependency`)
- [Construction availability under the licensing rules](ComparisonProofs.v) (`clusters`)

## Comparing different adjectives

With overt degree positions disabled, expressions in the specified fragment without named degrees survive independent shifts of adjective scales. A comparison across distinct adjective scales can change under such a shift.

- [Independent scale shifts separate cross-adjective comparisons](ComparisonProofs.v) (`subcomparative`)

## Reading the manuscript tables

Japanese comparison with a degree is marked % in the table. Coding it as no, as the prose says, leaves no exact fit for that row. Leaving it open or coding it as yes restores the assigned fit. How unavailable observations are coded also affects the exact test for scope and negative islands.

- [Sensitivity to Japanese and missing observations](ComparisonProofs.v) (`table`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
