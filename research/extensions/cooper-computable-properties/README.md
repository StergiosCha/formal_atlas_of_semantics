# Which functions can a TTR record store?

A study in the Formal Atlas of Semantics, developed by Stergios Chatzikyriakidis. The examples start from Robin Cooper’s *From Perception to Communication* (2023), in particular p. 104 and Appendix A4, A10 and A11.2. [Book](https://doi.org/10.1093/oso/9780192871312.001.0001) · [Read the study in the Atlas](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/#/extensions/cooper-computable-properties)

## Which functions did we start with?

The first joint model had a short list of named functions, including identity on individuals and identity on records of a given order. We checked its property type: none of those functions takes every record with an individual in x and returns a record type.

We tried both suggestions in Cooper’s account. For the labelled structures illustrated in Appendix A4, we reconstructed how a stored path can mark a position to fill. On atomic inputs with atomic outputs, our reconstruction gives identity and constant functions. We also tested the opposite assumption. If every set-theoretic function into a range with two distinguishable outputs has a representative, and every representative can be stored injectively in a record in its own domain, a classical diagonal argument gives a contradiction. That result depends on both assumptions.

- [The property type in the original model](baseline/BaselineObstruction.v#L6)
- [What the reconstructed atomic templates express](prior/CooperLambdaStructures.v#L232)
- [All set-theoretic functions and injective same-order storage](prior/CooperFullFunctionSpace.v#L45)

## Every dog has an owner

We gave a function two operations: read a field and look up its value in a table. Fido selects Mary and evidence that Mary owns Fido. Rex selects John and evidence that John owns Rex. Adding fields to a dog’s record preserves the answer when its identifying field stays the same.

A table witnesses “Every dog has an owner” exactly when each dog with valid evidence has a selected row with valid ownership evidence in the situation. A finite dog population with an owner and evidence for each dog admits such a table. The owner example returns an owner with evidence. The common-noun example below returns a type.

- [Fido, Rex and the ownership evidence](prior/OwnerProofs.v#L105)
- [When a table witnesses the universal claim](prior/OwnerProofs.v#L72)
- [Building a witness for a finite dog population](prior/OwnerExtensionProofs.v#L20)

## From a table to programs on whole records

Our first programmable model could inspect x and limited information in cont, and its classifiers could choose between two record types. It still missed a simple function: always return [x : Ind].

We then allowed finite programs to read the whole record. Fix a positive order. A program must halt on every admissible record with an individual in x and return a record-type code that passes the model’s formation test one order below. We proved a representation theorem for functions computed by ordinary counter programs on these encodings. Their compiled programs can be stored in cont and applied to the very record containing them. The evaluator checks the argument before running the program.

One checked program distinguishes two records that agree on x and cont by inspecting a third field. The accompanying applicative calculus has no closed derivation of Nothing.

- [A constant property missing from the two-output model](joint/ComputableProperty.v#L87)
- [Representing a program and applying it to its own record](general/CounterProofs.v#L4)
- [Exactly which inputs and encoded outputs the evaluator accepts](general/StoredExecutionProofs.v#L39)
- [Three programs, including one that reads a third field](general/WitnessProgramProofs.v#L87)
- [Consistency of the applicative fragment](general/CalculusProofs.v#L97)

## Can a field depend on the result?

On p. 104 Cooper’s common-noun construction takes a record r and returns a record type. With dog as the predicate and Fido in r.x, the result is [e : dog(Fido)]. Application returns this type even in a situation where it has no witness.

We proved that our dog program gives exactly the same answers as the named dog function on every input in the model’s typed application relation. It can therefore determine the type of another field. A record with fields arg and ev meets the resulting description exactly when ev witnesses [e : dog(arg.x)]. Rocq checks both an inhabited example and one for which every proposed evidence record fails.

- [Agreement between the program and the named function](family/FamilyUseProofs.v#L68)
- [What the dependent evidence field requires](family/FamilyUseProofs.v#L86)
- [An inhabited case and an empty case](family/FamilyUseProofs.v#L120)

## Why the lower-order condition matters

We asked whether every program admitted by our formation test could also have a function name usable inside a dependent field. A finite program can copy a function name from a record into the type it returns. If this program itself had such a name, applying it to a record carrying that name would construct a type inhabited exactly when it has no inhabitant. Rocq derives the contradiction under the joint model’s clauses.

The proposed output passes the Atlas rank test. To introduce one of its fields by A11.2, p. 410, the family would have to return types available at order 0. Its critical result already contains a dependent field and fails the order-0 test. Cooper gives sufficient premises for introducing a field. Whether one model can name every computable family restricted to outputs built under those premises remains open.

- [The finite program that cannot have an internal family name](compat/MachineObstruction.v#L169)
- [The lower-order typing premise that fails](compat/PayloadObstruction.v#L354)
- [Two concrete outputs that fail field introduction](family/FamilyUseProofs.v#L141)

## When are two stored programs the same property?

We chose to store program text. Two programs can return exactly the same result on every admissible input and still have different stored representations. A third program can read that difference. Identifying properties by the answers they give would therefore require a restriction on what other programs can observe.

This study belongs to Stergios Chatzikyriakidis’s Formal Atlas of Semantics. Claude assisted with the labelled-structure reconstruction and the set-theoretic argument. Astra assisted with the subsequent constructions and proofs. Rocq 8.20.1 checks the formal statements. The general proof of uniqueness for decoded type codes uses excluded middle as an explicit premise. The encoded representation, dog-field example, closed-bottom result and finite-program obstruction are constructive. The interpretation of the source remains open to independent review.

- [Different stored programs with the same results](general/IntensionalIdentity.v#L26)
- [A program that distinguishes the two representations](general/CodeInspection.v#L84)

## Reproduce the proofs

From a checkout of the Atlas with Rocq 8.20.1, run the following command.

```sh
python3 research/extensions/cooper-computable-properties/check.py --check
```

The script uses the checked-in TTR core and November model, compiles the study in a temporary directory and runs the independent kernel checker. The source hashes identify the exact files used. The verification log prints theorem statements and assumptions, including the explicit classical premises where they occur. [Verification](verification.txt) · [Formal specification](CONNECTION_SPEC.md)
