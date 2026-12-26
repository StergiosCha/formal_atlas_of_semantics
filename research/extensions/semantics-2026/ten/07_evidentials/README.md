# Reporting a claim without accepting it

Formal Atlas of Semantics · Stergios Chatzikyriakidis

A Heim-file interpretation separates the evidence a report adds from the proposition it reports. The comparison gives an exact condition under which reportative and direct-assertion commitments coincide.

## Sources

- Murray (2014), Varieties of update

## Evidence and reported content

In this file interpretation, a report commits the current context to its evidential condition, while a direct assertion additionally restricts it to the asserted proposition. Report and denial can therefore leave worlds available. Collapse_iff identifies when the two commitment patterns coincide.

- [A report retains worlds satisfying its evidence](MurrayProofs.v) (`report_commitment`)
- [A report can coexist with denial of its content](MurrayProofs.v) (`report_denial`)
- [Exact condition for report and direct assertion to coincide](MurrayProofs.v) (`collapse_iff`)

## Scope and source choices

The report first restricts the file by evidence and then proposes True relative to that file, matching the proposal of p1 in Murray’s Figure 3. Acceptance is modeled as carrying out the proposal, and denial is explicitly supplied the reported proposition. These are intersection-based commitment results, not a model of discourse infelicity, retraction or how speakers choose evidence.

The English contrast additionally requires direct evidence that excludes the possibility of the claim. Mere falsity does not suffice.

- [A report retains worlds satisfying its evidence](MurrayProofs.v) (`report_commitment`)
- [A report can coexist with denial of its content](MurrayProofs.v) (`report_denial`)
- [Check the extra premise for English](MurrayProofs.v) (`english_exclusion`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 07
```

The build uses temporary directories. The [verification log](../verification/07_evidentials.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
