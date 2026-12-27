# When named situations agree on every sentence

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Six names occur in the Cavern Club example. What changes if John and Paul name one person, or if there is an unnamed Beatle?

## Sources

- Stergios Chatzikyriakidis and Zhaohui Luo (2015), Using Signatures in Type Theory to Represent Situations

## A criterion for sentence agreement

The source’s §2.2, p.5, Example 1 and §3.2, pp.7–8, (2)–(4) and Example 2 motivate the comparison. For finitely and exhaustively listed source names and arbitrary unary predicates, agreement on every closed sentence holds exactly when named facts are preserved and reflected, the name map is injective, and every target individual is named. Structural induction handles nested universal and existential quantifiers. Necessity uses identity sentences and a finite domain-closure sentence. The proofs directly reuse the MTT core operations sub_comp, pred_lift, in_prop, every and some.

This is an isomorphism criterion for the Atlas sentence language. A separate example checks the manifest entry by reduction. The theorem makes no assumption about how LF inserts coercions.

- [Sentence agreement exactly requires facts, injectivity and exhaustive naming](SituationProofs.v) (`exact_criterion`)
- [The three conditions preserve closed sentence truth](SituationProofs.v) (`preservation`)

## Six people and an unnamed Beatle

The table on p.8 lists John, Paul, George, Ringo, Brian and Bob. The first four are Beatles and the first three play guitar. Adding an unnamed Beatle who does not play guitar preserves all named facts and distinctness of names, while changing the truth of “every Beatle either plays guitar or is Ringo”. This case isolates exhaustive naming as a condition on the comparison.

- [Concrete cases expose the role of exhaustive naming](SituationProofs.v) (`Cases.controls`)

## Five people isolate injectivity

The target carrier has exactly five inhabitants, JohnPaul, George5, Ringo5, Brian5 and Bob5. John and Paul map to the same inhabitant. Every target individual is named and the full unary predicate table is preserved, while John = Paul changes truth. This concrete quotient presentation requires no quotient axiom. The comparison concerns truth in an explicitly defined language with unary predicates, identity, connectives and quantifiers. Open interpretation of ordinary declarations is a modeling choice, and the authors’ intended situation may already fix six distinct people. LF coherence, conservativity and normalization lie outside the claims.

- [Sentence agreement exactly requires facts, injectivity and exhaustive naming](SituationProofs.v) (`exact_criterion`)
- [A five-person target isolates the need for distinct names](SituationProofs.v) (`FivePersonCases.isolated_injectivity`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1 and Python 3.

```sh
python3 ../check.py 10_signatures
```

The build uses temporary directories. The [verification log](../verification/10_signatures.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
