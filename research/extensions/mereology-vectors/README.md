# Mereology, sets and dependent vectors

Formal Atlas of Semantics · Stergios Chatzikyriakidis · 19 December 2026
Checked with Rocq 8.20.1. Independent review of the linguistic interpretations remains open.

[Explore the counterexample](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/research/mereology-vectors/index.html) · [Source decisions](notes/Sources.md) · [Kernel and assumptions log](verification.txt)

## Why does “eat two apples” work?

An event predicate is **quantized** if it cannot hold both of an event and of a proper part of that event. Suppose the same person ate exactly two apples. What rules out a smaller part of that very event in which they also ate exactly two apples?

There are two answers, with different hypotheses.

**Krifka’s general answer.** Fix the eater. In (50), uniqueness of a theme is local to the original theme. In (54), the eating relation is also cumulative. Suppose both x and y are themes of e. Cumulativity makes x ⊕ y a theme of e ⊕ e, which is just e. Now both x and y lie inside one candidate, so (50) forces x = y. Apply (49) to a proper subevent. Its theme must be a proper part of the original theme. Any quantized nominal predicate therefore transfers. The argument works with Krifka’s premises. [Derivation](proofs/Krifka.v#L76) · [Exact criterion for all predicates](proofs/Krifka.v#L82)

**What happens if we drop cumulativity and global uniqueness?** Take three object atoms a, b and c and two event atoms L and R. Write ab and LR for the corresponding sums. Use just these assignments.

| Event | Possible themes | Which satisfy the test predicate {ab, c}? |
|---|---|---|
| L | a, c | c |
| R | b | none |
| LR | ab | ab |

For LR and its theme ab, the only theme of L inside ab is a. So the extra assignment c does not break local uniqueness. Yet ab and c are incomparable, whereas L is a proper part of LR. The object predicate is quantized and the event predicate fails that test. Both domains satisfy (1), including unique remainders, and the relation satisfies every clause of (51). It fails (43) and (44). This is a test of weakened premises. In this model, {ab, c} is the [only quantized extension with nested event witnesses](proofs/Rival.v). [Model and proof](proofs/KrifkaExamples.v#L59)

**Our result for fixed counts.** The test predicate above mixes a two-atom sum with a singleton. Can the same failure happen for an exhaustive count of two apples? Under the following conditions, no.

1. The two domains are partially ordered. For a related object and event, (47) and (50) give each part on either side exactly one corresponding part inside the other.
2. An object atom must correspond to an event atom. Otherwise a smaller event would have to correspond to that same object atom, contradicting local uniqueness. The converse works the same way. An enumeration of n object atoms therefore gives an enumeration of n event atoms and conversely. The proof constructs the finite enumeration without a choice axiom.
3. Every event has atomic parts, and strong supplementation makes inclusion of atomic parts reflect parthood. Two nested events with the same finite number of atoms must then coincide.

This gives quantization for **every fixed numeral** interpreted as a duplicate-free enumeration of all atomic parts of its theme, with a nominal restriction on each. It needs neither global uniqueness nor cumulativity. It does require the indicated counting units. If an apple is divisible into relevant smaller parts, the interpretation needs further work.

[Local correspondence](proofs/CountTransfer.v#L65) · [Numeral theorem](proofs/CountTransfer.v#L74) · [Same countermodel, different result](proofs/CountTransfer.v#L93) · [Quantization implies telicity under (35)](proofs/Krifka.v#L92)

## Is mereology another language for mathematics?

Yes. One must specify the primitive relations and the axioms. In semantics the domain of individuals may carry its own part relation while the surrounding mathematics uses sets or dependent types. Champollion explicitly discusses this choice in §2.3.3 of *Parts of a Whole*.

| Passage between descriptions | What can be recovered? |
|---|---|
| Individual → its atoms | With atomicity and positive strong supplementation, parthood is inclusion of atomic parts. With inhabited fusions, every inhabited predicate of atoms represents one individual. [Proof](proofs/AtomicSums.v#L49) |
| Inclusion → membership | No parameter-free first-order formula of inclusion and equality defines membership on the binary codes of hereditarily finite sets. Add the singleton operation and x ∈ y iff {x} ⊆ y. [Proof](proofs/Inclusion.v#L58) |
| Sets of finite observations → regions | Every nonempty regular region splits into disjoint subregions. Every inhabited family has a fusion unique up to mutual inclusion. Well-founded membership is compatible with atomless parthood. [Proof](proofs/Regions.v#L77) |
| Binary sums → arbitrary joins | In Hovda’s example every binary sum works. The least upper bound of all positive singletons also contains zero. It fails the required coverage test. [Proof](proofs/Infinite.v#L102) |
| Individual sum → material constitution | The same material can constitute two decks and 104 cards. Separate lists and a common coverage map check the two counts. [Proof](proofs/SumExamples.v#L81) |

## What survives when a vector becomes a sum?

For nonempty vectors of atoms, sum equality is equality of membership under the representation assumptions. On duplicate-free vectors it is permutation equivalence. The vectors [a, b], [b, a] and [a, a, b] have the same sum. The first entry and raw length are lost. A test survives exactly when it is constant on vectors with the same members. [Proofs](proofs/VectorSums.v#L71)

In the December paper, Ada, Ben and Cy each move the piano ten metres east. Three successive solo moves and one joint move agree on the participant sum and on each displacement. Only the joint history satisfies *together*. With the event relation retained, both *each* and *together* can be tested using the sum. Losing the common event is a different operation from losing order and repetition. [General transfer](proofs/Piano.v#L25) · [History comparison](proofs/Piano.v#L99)

## Reproduce and review

Open [the exercise](../../../atlas_data/site/research/mereology-vectors/index.html) locally to try all 128 noun extensions with and without the extra assignment. The illustration runs in JavaScript. Run `node check_reader.cjs` to check all 256 outcomes against explicit part pairs. For an independent rendering test, run `python3 check_webkit.py` with PyQt5 and QtWebKit installed. We checked all 256 outcomes in offscreen WebKit at widths of 360 and 1024 pixels and inspected the rendered page at both widths.

Run `python3 check.py` here with Rocq 8.20.1 on the path. It copies the sources to a fresh temporary directory, compiles them, prints definitions and proof assumptions after section closure, and runs two independent `coqchk -silent -o` checks.

- The main development has **28 theorems, 82 lemmas and 29 examples**. All 139 are closed under the global context. Logical premises such as excluded middle remain explicit where required.
- The [legacy bridge](proofs/LegacyLinkBridge.v) has three theorems and an example. Two are closed. The John and Mary theorem uses the old algebraic and lexical assumptions. The star comparison uses its declared carrier and sum. The full legacy environment also loads unused assumptions, listed separately by the kernel.
- The count is of proof declarations, including supporting lemmas. The historical survey grades and the hosted execution library are unchanged.

[Hovda](notes/Hovda_CONNECTION_SPEC.md) · [Link](notes/Link_CONNECTION_SPEC.md) · [Krifka](notes/Krifka_CONNECTION_SPEC.md) · [Dependent vectors and events](notes/Vectors_CONNECTION_SPEC.md)
