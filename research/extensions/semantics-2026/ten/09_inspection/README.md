# What revealing a value lets you know

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Inspection keeps worlds that agree with the observed value. A sequence of inspections settles another value everywhere exactly when the combined answer partition refines that value’s partition.

## Sources

- van Eijck, Gattinger and Wang (2017), Knowing Values and Public Inspection

## Inspection as answer restriction

For arbitrary finite lists of inspected values, updating intersects the initial state with their common answer cell. Guaranteed knowledge of another value is exactly refinement of its answer partition. The dependency results recover standard Armstrong conditions.

- [A sequence of inspections intersects answer cells](InspectionProofs.v) (`inspection_cell`)
- [Guaranteed knowledge is partition refinement](InspectionProofs.v) (`global_refinement`)
- [Pointwise functional dependencies obey Armstrong conditions](InspectionProofs.v) (`armstrong`)

## Scope and source choices

The initial unrestricted world set matches the single-agent model in Definition 2, checked against the source. Inspection is represented by eliminating worlds at a fixed actual world. This is a pointed single-agent interpretation, not a full account of nested evaluation across agents. The disjunction example distinguishes a dependency that can vary locally from one fixed global dependency.

- [Guaranteed knowledge is partition refinement](InspectionProofs.v) (`global_refinement`)
- [A local disjunction need not pick one global dependency](InspectionProofs.v) (`pointed_disjunction`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 09
```

The build uses temporary directories. The [verification log](../verification/09_inspection.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
