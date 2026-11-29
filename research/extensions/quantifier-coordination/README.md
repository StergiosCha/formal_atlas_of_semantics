# When can a quantifier move across “and”?

**Rocq results, 29 November 2026.** This checkpoint connects Jon Barwise and Robin Cooper’s *Generalized Quantifiers and Natural Language* (1981) with Barbara Partee and Mats Rooth’s *Generalized Conjunction and Type Ambiguity* (1983). It starts from Partee and Rooth’s example “John caught and ate a fish”. [Source passages and formalisation choices](SPEC.md)

## From one fish to a classification

Let *C* be the fish John caught and *A* the fish John ate. Partee and Rooth’s low coordination applies a quantifier *Q* to the fish in both sets. Their high coordination applies *Q* to each set separately, then conjoins the results. For a trout and a perch, John can catch the trout and eat the perch. *Some fish* then makes the second reading true and the first false. For strict majority, let him catch the trout and the perch and eat the perch and the bream. Both separate majorities are true. Only one of the three fish witnesses both verbs.

The general theorem fixes a finite universe with decidable identity and considers quantifiers that respect equality of scope extensions, accept the whole universe and reject the empty scope. **The two typed readings agree for every pair of verbs exactly when there is a fixed nonempty group B such that Q accepts a scope precisely when it contains every member of B.** The theorem imports and interprets the actual low and high typed terms in the preceding coordination checkpoint. Its scope is Boolean verb extensions on the observed universe, with a fixed subject for evaluating the verbs. [Proof comparing the two readings](CoordinationReadingProofs.v) · [Finite classification and reconstruction](QuantifierCoordinationProofs.v)

The proof gives a way to recover B. Omit one individual from the full scope and ask whether Q still accepts it. The individuals whose omission changes the answer are exactly the members of B. To see why these tests suffice, write any finite scope as the intersection of the scopes that omit each individual missing from it. Q preserves that intersection. The recovered group is unique up to agreement on the observed universe.

**If the quantifier lives on the fish and treats the fish alike under renaming, B consists of all the fish.** The defined-case result also covers a noun restrictor inside a larger universe containing other individuals. The “lives on” hypothesis makes the other individuals irrelevant. Any member of B can be exchanged with any fish. Since B has a member and every such exchange preserves truth, B contains every fish. Selecting just the trout gives an example of intersection preservation when the renaming hypothesis is dropped. [Statement and counterexample](QuantifierCoordination.v)

On an infinite domain a further possibility arises. On the natural numbers, “all but finitely many” preserves conjunction and every bijective renaming. It accepts the scope that omits any one number and rejects the empty scope. Consequently no fixed group can generate it. The Rocq proof uses Boolean scopes and a proposition-valued quantifier on those scopes. [Infinite-domain proofs](CoordinationReadingProofs.v)

## “Both fish” and presupposition

Barwise and Cooper’s S5(d) interprets *both* as *the two*. The noun phrase denotes the universal over the fish when there are exactly two fish. Otherwise it has no denotation. The Rocq interpretation places the failure at the point where the determiner takes its noun argument. For the outer connective we made the strong Kleene choice suggested as a possibility on p. 171. In this comparison the two occurrences have the same noun restrictor, so they have the same definedness.

| Fish in the restrictor | What John did | Quantify over the coordinated verbs | Conjoin the quantified clauses |
| --- | --- | --- | --- |
| Trout and perch | Caught and ate both | True | True |
| Trout and perch | Caught both and ate only the perch among them | False | False |
| Trout, perch and bream | Caught the first two and ate the last two | Undefined | Undefined |

The equality holds for every finite model and all pairs of total scope predicates. When the universe lists each individual once, the cardinality test succeeds exactly when two distinct individuals exhaust the noun extension. The development also recovers the finite versions of the source's Appendix C results. Under C2 a principal quantifier lives on a restrictor exactly when the generator lies inside it. Under C3 a definite determiner living on its restrictor accepts that restrictor wherever it is defined. [Statements and lexical examples](QuantifierCoordination.v) · [Proofs](QuantifierCoordinationProofs.v)

## Rebuild and verification

Run `python3 check.py` from this folder with Rocq 8.20.1 on the path. The checker verifies the hashes of all three imported sources, builds the developments in an empty temporary directory, runs the separate Rocq kernel checker and prints the assumptions for every new theorem, lemma and named example. It also reruns the independent finite enumeration. [Verification script](check.py)

| Individuals | Normalized quantifier tables | Preserve conjunction | Also invariant under every permutation |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 1 |
| 2 | 4 | 3 | 1 |
| 3 | 64 | 7 | 1 |
| 4 | 16,384 | 15 | 1 |

The [Atlas quantifier development](../../../atlas/model_theoretic/GQ_Properties.v) used for these proofs is pinned to revision `acd182c7c08ad7cff87dcd90e1cb974ca5048377`.

The other imports are the [Chatzikyriakidis–Luo](../coordination/CLCoordination.v) and [Partee–Rooth](../coordination/ParteeRooth.v) modules. Independent source review is pending.

[Kernel check and assumption reports](verification.txt)
