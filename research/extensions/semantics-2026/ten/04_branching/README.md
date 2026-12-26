# Did the students read the same books?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two classes can have the same number of books per student and readers per book. Only one may contain two students who read the same two books.

## Sources

- Jakub Szymanik (2010), Computational Complexity of Polyadic Lifts of Generalized Quantifiers in Natural Language

## Shared and individual lists

The threshold fragment of Definitions 17 and 20 compares a single group of books read by every selected student with a separate list for each student. The shared reading implies the individual reading. Matching row and column counts do not settle whether there is a shared group.

- [From branching to iteration](BranchingProofs.v) (`branch_iteration`)
- [Compare two relations with matching counts](BranchingProofs.v) (`degrees_insufficient`)

## Finding witnesses

On duplicate-free input lists the search selects groups on one side and counts their common neighbours. It returns witnesses of the required sizes or rules them out. The proof establishes correctness for numerical thresholds. The paper’s complexity classification and proportional determiners are outside the fragment.

- [Check the search result](BranchingProofs.v) (`certificates`)
- [See why repeated list entries matter](BranchingProofs.v) (`duplicate_failure`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 04
```

The build uses temporary directories. The [verification log](../verification/04_branching.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
