# Why rescaling counts leaves the answer unchanged

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Repeated smoothing and normalization preserve the distribution when all counts are multiplied by a positive factor. An additional decision rule contrasts finding a search region with identifying a meeting square.

## Sources

- Potts (2012), Goal-Driven Answers in the Cards Dialogue Corpus

## Smoothing and normalization

Assume nonnegative counts with positive total mass and nonempty neighbour lists on a valid board. Multiplying all counts by a positive factor leaves the normalized distribution unchanged at every finite smoothing depth. Definition 4 divides by the number of neighbours. On two adjacent cells, (2, 0) becomes (4, 2), then normalizes to (2/3, 1/3). Raw mass can change.

- [Smoothing yields a normalized distribution under board conditions](PottsProofs.v) (`distribution`)
- [Positive rescaling survives any finite smoothing depth](PottsProofs.v) (`scale_invariant`)
- [Compute the change in total mass](PottsProofs.v) (`changed_mass`)

## Decisions and their limits

Our additional decision rule considers every square with positive probability. An answer can identify a search region while leaving the meeting square open. The four-square contrast uses raw counts. With open, symmetric adjacency, smoothing immediately spreads support to neighbours. A unique meeting square can therefore disappear. The test makes no prediction about player behaviour.

- [Rescaling preserves the added support-based decisions](PottsProofs.v) (`decisions_preserved`)
- [Raw location meanings separate region and meeting goals](PottsProofs.v) (`four_squares`)
- [Change the smoothing depth on four squares](PottsProofs.v) (`depth_changes_search`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 08
```

The build uses temporary directories. The [verification log](../verification/08_cards.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
