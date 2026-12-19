# Sources, formalisation choices and dependencies

## Foundations

Paul Hovda, [What is classical mereology?](https://doi.org/10.1007/s10992-008-9092-4), [author draft](https://www.reed.edu/philosophy/hovda/publications/WICM1a.pdf), pp. 4–9, 14–19, notes 19 and 22. We use inhabited predicates for the existence requirements. The displayed formula for a “minimal upper bound” places it below every upper bound. We call this a least upper bound. On p. 16 the displayed set-builder refers to B where the construction and footnote require finite subsets of A. We take A to be the naturals. Only in this example does zero as a bit mask denote the entire domain.

Lucas Champollion, *Parts of a Whole* (2017), §2.3.3, pp. 18–19. Champollion discusses the foundational comparison and the practical advantages of keeping both singular and plural individuals at type e. He also cites philosophical motivation in Link. The statement about membership chains requires care. Foundation concerns membership. If parthood is modelled by inclusion in a selected family of sets, it need not be well-founded. The [region construction](../proofs/Regions_spec.v) is an Atlas example. It uses predicates on finite strings and mutual inclusion as equality. It makes no claim to formalise ZFC inside Rocq.

Joel David Hamkins and Makoto Kikuchi, [Set-theoretic mereology](https://arxiv.org/abs/1601.06593), Theorem 2, p. 5, Corollary 11 and Theorem 13. We adapt the transposition argument to natural numbers interpreted as binary codes for hereditarily finite sets. Here zero codes the empty set, one its singleton and two the singleton of one. Swapping bit positions zero and one fixes zero and sends one to two. It preserves inclusion. Zero belongs to one and does not belong to two. The induction on first-order formulae covers equality, inclusion, falsity, conjunction, disjunction, implication and both quantifiers. The result concerns these codes and this language. It does not prove the paper’s classification of all models.

## Plurality and events

Godehard Link, *The Logical Analysis of Plurals and Mass Terms* (1983), 2002 reprint pp. 130–131, (15)–(19). The nonzero individual fragment uses arbitrary inhabited fusions for the full star and inductive binary construction for finite star. The 104 material positions in our example are indexed by one of two decks and a number from zero to 51. This comparison uses ordinary identity.

Manfred Krifka, [The Origins of Telicity](https://doi.org/10.1007/978-94-011-3969-4_9), [author PDF](https://amor.cms.hu-berlin.de/~h2816i3x/Publications/TELICITY.pdf), pp. 2–3, 8–10, 12–15. See (1) for remainders, (3)–(4) for cumulativity and quantization, (35)–(37) for telicity and (41), (43)–(54) for thematic relations. We keep both witnesses in (3), both local bounds in (47) and (50), and the nontriviality requirement in (51). The relation relates an object to an event at fixed subject. Our rival is a deliberately weakened relation. The exact transfer test, fixed-count result and uniqueness of the failing extension within that rival are Atlas comparisons. Priority has not been assessed.

Stergios Chatzikyriakidis and Zhaohui Luo, [An Account of Natural Language Coordination in Type Theory with Coercive Subtyping](https://doi.org/10.1007/978-3-642-41578-4_3), CSLP 2012, revised proceedings 2013, authors’ copy §3.3, (32)–(39). The connection concerns the number of argument places and the number of distinct individuals. *Dependent Events and Located Vectors*, manuscript dated 1 December, example 1, Lemma 1, Proposition 4 and “One event or one per porter”. We retain the exact-agent convention. A qualifying group move also qualifies for each person on the participation reading. The count is exhaustive over the selected sum. No general linguistic claim forces every event domain to be atomic.

## Reused modules

The [verification log](../verification.txt) lists the SHA-256 of each module. The [build](../check.py) copies six existing files from their original Atlas locations. The November copy of DVE_Unification is byte-identical to that in the December supplement. DVE_Selection supplies the December definitions of support and enumeration.

The main analysis has no global axiom dependencies. The separate LegacyLinkBridge imports the older Link, Greek and plural modules. Its John and Mary result uses the published algebraic assumptions and the atomicity of both individuals. Its star correspondence uses the earlier entity type and sum. The other two results in this bridge are closed.
