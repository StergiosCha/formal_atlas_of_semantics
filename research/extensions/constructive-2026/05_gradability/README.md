# Which dimensions count for “healthy”?

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Dan passes the heart and cholesterol checks but fails the blood pressure check. A single exception separates “all” from “most” and lets us ask which dimension changes the verdict.

## Sources

- Stergios Chatzikyriakidis and Zhaohui Luo (2022), Gradability in MTT-Semantics, LNCS 13206, pp. 38–59, DOI 10.1007/978-3-030-98479-3_3

## Finding a failed dimension

In §3.3 of the author version, pp. 11–12, (33) requires success on every dimension and (34) negates that condition. The Atlas uses a complete finite list and a Boolean test that agrees with the property on every dimension. Under these assumptions it can return a failed dimension. For Dan it returns blood pressure.

Appendix A.2, pp. 22–23, leaves HEALTHY3 and HEALTHY4 as aborted proof attempts. Dan’s profile refutes both proposed implications. A passing dimension can coexist with a failure, and a failed dimension itself rules out universal success.

The appendix leaves the health predicate unspecified. Assigning the printed individual John the same profile as Dan gives a permissible interpretation of that predicate.

- [Connect universal and existential readings to finite tests](DimensionsProofs.v) (`reflected_readings`)
- [Compute the blood pressure witness](DimensionsProofs.v) (`blood_selected`)
- [Test the two aborted implications](DimensionsProofs.v) (`failed_implications`)

## When the majority changes

Equation (35) suggests varying both the relevant dimensions and the quantifier. The Atlas uses a strict majority and counts each dimension once. With exactly one genuine exception, a majority passes exactly when there are at least three dimensions.

Adding one passing dimension creates a majority precisely from a tie. Adding one failing dimension removes a majority precisely when passes led by one. Counting the same dimension twice can distort that comparison.

- [Find the smallest panel allowing one exception](DimensionsProofs.v) (`except_majority`)
- [Locate both majority boundaries](DimensionsProofs.v) (`pivot`)
- [See how repetition changes the verdict](DimensionsProofs.v) (`duplicate_dimension`)

## How many exceptions are needed?

The Atlas asks how many dimensions must be set aside so every retained check passes. On a list without repetitions, the failed dimensions give a smallest possible removal list. This concerns the truth of the chosen tests and leaves the conversational acceptability of exception phrases open.

- [Prove the minimum number of removals](DimensionsProofs.v) (`repair_budget`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 05_gradability
```

The build uses temporary directories. The [verification log](../verification/05_gradability.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
