# Incremental witnesses and common record supertypes

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two descriptions agree on no fields. A record can then satisfy their common requirements while satisfying neither description.

## Sources

- Julian Hough and Matthew Purver (2017), Probabilistic Record Type Lattices for Incremental Reference Processing

## Incremental record construction

Definition 1 on p.194, Definition 2 on p.195 and §§3.1.2–3 on p.196 motivate a fragment of finite independent Boolean singleton fields. Adding a fresh batch constructs an actual well-formed functional TTR witness. Freshness checks every old record field, including fields beyond its requirements. Core merge support specializes the imported TTR.merge_sound theorem.

- [Fresh field batches preserve functional record witnesses](LatticesProofs.v) (`functional_incremental`)

## Exact inclusion and least common supertype

For a well-formed source schema, semantic inclusion of all record witnesses is equivalent to reverse inclusion of required fields. Common fields form the least semantic common supertype among schemas in this fragment. These results formalize the record ordering discussed in §3.2 and Figure 2 on pp.199–201.

- [Semantic inclusion exactly matches reverse field inclusion](LatticesProofs.v) (`subtype_exact`)
- [Common fields give the least semantic common supertype](LatticesProofs.v) (`common_is_minimal`)

## Common fields and disjunction

Take independent Boolean colour and shape fields. Schemas requiring (true,true) and (false,false) have empty common requirements, so any record meets them. A mixed record (true,false) satisfies their common-field supertype while satisfying neither original schema. Opposing requirements on one label have no common witness. Probability estimation, dependent fields, reference selection and disfluency algorithms lie outside this constructive record fragment.

- [A common supertype admits witnesses beyond either schema](LatticesProofs.v) (`join_not_disjunction`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 07_record_lattices
```

The build uses temporary directories. The [verification log](../verification/07_record_lattices.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
