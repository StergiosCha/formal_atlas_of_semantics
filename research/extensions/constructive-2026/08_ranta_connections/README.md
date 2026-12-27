# What does a train description hide?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Given a proposed grouping of trains and the advertised endpoints, can we reconstruct the missing transfer proofs from the timetable?

## Sources

- Ranta (2004), Grammatical Framework — A Type-Theoretical Grammar Formalism

## Recovering omitted evidence

Ranta (2004), preprint page 16, sections 4.3–4.4, requires a shared middle city and evidence of Before in Connect. Here a flattened sequence satisfies the transfer condition exactly when every consecutive pair has matching cities and a strict time increase. Together with matching endpoints, that condition reconstructs typed Train evidence. Any regrouping of the same sequence admits a transfer of evidence.

- [Reduce transfers to consecutive legs](TrainProofs.v) (`adjacency`)
- [Reconstruct a typed connection](TrainProofs.v) (`reconstruction`)
- [Transfer evidence across regrouping](TrainProofs.v) (`regroup`)

## Checking the route

With decidable city equality, the checker returns a derivation or refutes every candidate derivation. The printed route succeeds under the supplied schedule. A simultaneous departure and a transfer from the wrong station fail.

- [Return a derivation or a refutation](TrainProofs.v) (`check_connection`)
- [Check the printed route](TrainProofs.v) (`printed_trip`)
- [Reject a simultaneous transfer](TrainProofs.v) (`simultaneous`)
- [Reject a mismatched station](TrainProofs.v) (`wrong_station`)

## What the timetable assumes

The source supplies the route and hides the transfer proof. Exact times and the natural-number time model are choices of this study. Inputs retain unambiguous leg identifiers and separately advertised endpoints. Service dates, minimum platform times, lexical ambiguity and GF parsing lie outside the checker.

- [Return a derivation or a refutation](TrainProofs.v) (`check_connection`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 08_ranta_connections
```

The build uses temporary directories. The [verification log](../verification/08_ranta_connections.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
