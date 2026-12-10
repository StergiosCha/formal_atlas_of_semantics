# Records that store functions, and function types with all set-theoretic functions

Proof: [CooperFullFunctionSpace.v](CooperFullFunctionSpace.v). To rebuild and audit it, run `python3 check.py` (Rocq 8.20.1). The proofs use no axioms.

## Question

The [joint model](../COOPER_JOINT_MODEL_2026-11-27/CooperJoint.v) satisfies a fragment of Cooper's clauses with a small, hand-picked function space. Can it be rebuilt so that a function type is witnessed by every set-theoretic function?

## Answer

Not when three conditions hold together for a function type `(T1 → T2)`:

1. the witnesses of `T1` form a set;
2. every set-theoretic function from that set to the witnesses of `T2` is available as a witness;
3. each witness of `(T1 → T2)` can be stored, at the same order, in a witness of `T1`.

A4 states the domain and range a witness must have. It does not say that every function is available. Condition 2 is an added assumption and is the one under test. A11 supports condition 3 when `T1` is `Rec` or a record type such as `[x : Ind]`. Negation, dependent fields and the orders play no part.

## Source

R. Cooper, *From Perception to Communication* (OUP 2023), printed pagination.

| Clause | Content used |
| --- | --- |
| A4, clause 2, p. 401 | `f : (T1 → T2)` iff `f` is a function whose domain is `{a ∣ a : T1}` and whose range is included in `{a ∣ a : T2}` |
| A11.1, p. 407 | a record is a finite labelled set each of whose values is of some type of the same type system |
| A11.2, clauses 1–2, p. 409 | `r : Rec` iff `r` is a record |
| A11.2, clauses 5–6, p. 409 | `r : [ℓ : T]` iff `r : Rec`, `⟨ℓ, a⟩ ∈ r` and `a : T` |
| Ch. 3, (30)–(31), p. 104 | `Ppty = ([x : Ind] → RecType)`; a sign stores a property in its `cont` field |

A function type and `Rec` belong to the same system of complex types. A witness of `(Rec → T)` at order n is therefore a value that a record of order n may store. The orders of A10 separate `Type^n` from its members. They do not separate a function from the records in its domain.

## Statements

Each statement is proved from hypotheses that restate the clauses above for one order and one possibility, plus the added assumption where it is named. The hypotheses are a reading of the source and are open to correction.

1. `no_full_function_space`. Let every function from the witnesses of `T1` to the witnesses of `T2` witness `(T1 → T2)`. Let each such witness be storable, injectively, in a witness of `T1`. Let `T2` have two witnesses. Then a contradiction follows. This is Cantor's diagonal argument.
2. `records_and_all_functions`. A4, A11.1 and A11.2 (1–2), together with the added assumption that every set-theoretic function is the graph of a function object, are contradictory. The type used is `(Rec → Rec)`; the two records are `∅` and `{⟨ℓ, ∅⟩}`.
3. `no_wellfounded_function_on_records`. If functions are sets of ordered pairs and sets are well-founded, then no `(Rec → T)` has a witness. A witness `f` could be stored in the record `{⟨ℓ, f⟩}`, which is then in the domain of `f` and so inside `f`. This statement does not assume that every function is a witness.
4. `property_type_and_all_functions`. The contradiction of statement 2 for `Ppty`, using one individual `j`, the record `{⟨x, j⟩, ⟨ℓ, P⟩}` and two record types.

## Conditions under which a model exists

| What is given up | Result | Status |
| --- | --- | --- |
| "Every function is a witness", for record domains; functions are objects with an application map and are not sets of pairs | The joint model, `joint_model_exists` | Proved |
| The same, with functions presented by finite labelled structures (A4, pp. 402–403) | Countably many functions; a structure does not contain its arguments | Stated, not proved |
| A record may store only values typed at a lower rank than itself | All functions can be kept; a sign could then not be an argument of a property it stores | Stated, not proved |
| The witnesses of `Rec` form a set | No function has that domain, so every `(Rec → T)` is empty | Not a repair |

Function types over domains that store nothing, such as `(Ind → Ind)`, are not touched by any of the four statements.

## Limits

- The size argument is classical. No claim is made that its application to these clauses is new; one web search found no statement of it.
- No model was built for the second and third rows of the table.
- Non-well-founded set theory was not examined beyond the remark that statement 1 does not use foundation.
- Partial function types, set types, merges and the modal dimension were not considered.

## Review

An independent review of 9 December 2026 rebuilt the file and audited each hypothesis against the source. It found the diagonal proof correct and classed the result as conditional on the three conditions above. Two changes it asked for are made in this version: the A4 hypothesis now requires the object to be a function, and the storage hypotheses now cover only the empty record and witnesses of function types. It also checked that the hypotheses are independent: a model exists when fullness is dropped, and another when the two distinct records are dropped.

This study is not listed in the Atlas site.
