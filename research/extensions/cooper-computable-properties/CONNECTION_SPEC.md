# Fixed-order record properties

## Question

At order k+1, can every program that terminates on every admissible record of type [x : Ind] and returns a record-type code formed at k be represented, stored in an input record and applied there? Does allowing such programs as families for dependent fields preserve the earlier joint clauses?

## Sources and fragments

Cooper (2023), p. 104 (30)–(31), A4 p. 401, A10 p. 406 and A11.2 pp. 409–410. At order n the witnesses of Typeⁿ are the types of the preceding order. On p. 410 clause 1 gives sufficient premises for introducing a dependent field. Clause 2 characterizes its witnesses in the system at order n. The joint model and its formal clauses are those of the December 12 consistency checkpoint. We use its real type and value syntax, record admission, projection, record universes and witness relation. The finite programming language, its encodings, calling convention and object calculus are our constructions.

## Objects

A property argument is any admitted joint record with an individual in field 0. Programs operate on finite trees encoding every field, nested value and type constructor. The permitted outputs of the fixed-order arrow are exactly encodings of joint record-type codes formed at k. Program objects are finite tagged records carrying their order and source number. Program identity in this construction is intensional. A program may inspect the representation stored in a record.

## Maps and relations

Encode joint records and types as trees. Relate a machine's run on that full input to an output type code and the existing record-universe judgment. Reify program source as a storable value. Compare the ordinary arrow with using its outputs as dependent type families. Compare the typed graph with a named family in the earlier joint model. A matching name lets the program supply a unary dependent field under A11.2. The stored evaluator tests the argument using joint-model projection before running the machine.

## Proposed statements

Every program satisfying the domain-totality and output-formation condition has a stored representative with the exact typed graph. Every represented graph admits a program witness. Each such property can be stored and applied at the same order. The applicative object calculus is sound and has no closed derivation of Nothing. Check whether the stronger dependent-family interpretation is compatible with outputs admitted by Boolean formation alone, and identify the exact lower-order formation premises of any counterexample.

## Evidence

Use constant [x : Ind], the common-noun property applied to dog, a third-field discriminator on two records agreeing on x and cont, and actual stored-program self-application. For a positive dependent field, compare the dog program with the actual named family on all inputs, then check a record carrying evidence and an empty evidence case. For the two inspectors, use the individual identity function as a fixed input name to test lower-order introduction directly. Check an explicit numerical machine simulation, injectivity of input encodings and the kernel assumptions of the final results.

## Limits

Machine totality on the domain is a semantic condition. Full coverage concerns the stated machine, inputs, output quotations and order. Semantic equality of programs, effective canonicalization and permission to use a newly stored program as a named dependent type family are separate choices.

## Decisions needed

When programs have the same typed graph, may a context distinguish their source? Is every ambient rank-formed record type available, or only a record type that meets the source’s introduction rules at its own order?
