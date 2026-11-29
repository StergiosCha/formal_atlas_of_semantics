# Which types admit coordination?

## Question
Can Figure 1 license the examples in §3.1 without treating every Rocq type as a linguistic type? Does the type of a coordinator determine its truth conditions?

## Sources and fragments
Stergios Chatzikyriakidis and Zhaohui Luo, *An Account of Natural Language Coordination in Type Theory with Coercive Subtyping*, CSLP 2012, revised proceedings 2013, author copy pp. 6–7, Figure 1, (18)–(20), and footnote 15. Appendix A.1, pp. 16–17, supplies the successful Human and unsuccessful Man typings. Section 3.3, pp. 10–12, (34)–(37), gives a second, vector-based entry for collective predication. The existing CL2012_Collective_Coordination_spec.v already investigates concatenation and participant identity.

## Objects
Represent the Russell-style judgements “A is in LType” and “B is in PType” by families of formation witnesses. Keep the universe of common-noun names distinct from its carriers. An interface supplies the positive rules, including the dependent product rule. Clients can supply more formation witnesses. Our implementation also assumes access to the carrier of each noun.

## Maps and relations
The denotation of an admitted type is its Rocq carrier. Names of unlike noun types can enter one coordination after the selected maps into Human. A proposed observation law compares a coordinator at Prop with ordinary conjunction. In the comparison with Partee and Rooth the shared functional cases also require an application law.

## Proposed statements
Derive formation for the quantified categories in (18) and (19). Exhibit a model of the listed rules with a Rocq type for which admission is impossible. Test whether a coordinator of type (20) alone forces conjunction at Prop.

## Evidence
Compile both inferred formation witnesses, the common-carrier name example and a rejected direct application at Man. Use a concrete interpretation of the interface and a left-projection coordinator as a counterexample to the proposed implication from typing to Boolean meaning.

## Limits
Our formation witnesses and their interpretation in the countermodel are metatheoretic devices. Their values carry no intended linguistic meaning. The Appendix A.1 test uses Stergios and Mary. We use John and Mary with the same two noun types to connect to the other papers. The model does not characterize every admissible linguistic type or implement a coercive-subtyping kernel. The pointwise law in the comparison is an additional interpretation.

## Verification

From the repository root, run `python3 research/extensions/coordination/check.py` with Rocq 8.20.1. The examples and formation definitions compile. The general statements in this file await proof.

[Kernel check and assumption reports](verification.txt)
