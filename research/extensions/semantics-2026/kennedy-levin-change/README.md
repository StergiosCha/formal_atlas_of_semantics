# Measuring how much an object changes

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A shirt dries and then stays dry. The whole interval shows change, but its final part does not. What must a trajectory satisfy for every subinterval to count?

## Sources

- Kennedy and Levin (2008), Measure of Change: The Adjectival Core of Degree Achievements

## Change throughout an interval

In a rational-time model, the minimum reading holds on every positive-length subinterval exactly when the measure increases strictly throughout. A drying trajectory that levels off separates change over the whole interval from this stronger requirement.

- [A criterion for change on every subinterval](ChangeProofs.v) (`subinterval`)

## Starting at the endpoint

The derived measure takes the greater of the initial and final values. Its maximum reading can therefore succeed when the object starts at the maximum. Excluding that initial state makes the reading equivalent to reaching the maximum at the end.

- [How initial maximality affects the endpoint test](ChangeProofs.v) (`telic_truth`)

## Where is zero?

The February 2007 draft calls the starting point a derived zero. Comparing an absolute coordinate directly with a measure phrase can make an unchanged twenty-inch gap pass a six-inch test. Subtracting the initial coordinate measures the increase from that origin.

- [Absolute coordinates versus amounts of change](ChangeProofs.v) (`measure_phrase`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
