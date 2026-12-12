# Cooper's lambda structures: what application does and what they can express

Proof: [CooperLambdaStructures.v](CooperLambdaStructures.v). To rebuild and audit it, run `python3 check.py` (Rocq 8.20.1). The proofs use no axioms.

Source: R. Cooper, *From Perception to Communication* (OUP 2023), Appendix A1 (labelled sets and paths, pp. 398–399) and A4 (functions as labelled sets, pp. 401–403).

## What the source gives and what is added here

The source gives three example structures (pp. 402–403) and says they use "a variant of de Bruijn indexing". It gives no general definition of the encoding and no definition of application on the structures. The definitions in this folder are a reconstruction.

**Reading adopted.** A bound occurrence holds the path from the root of its binding lambda structure to the occurrence itself. All three examples fit this reading.

**Application.** To apply a structure to an argument, replace every quoted path that equals its own position by the argument, and return the body.

## What is proved

| # | Statement | Theorem |
|---|---|---|
| 1 | The two-binder example of p. 402, applied to a, gives the structure for λv2. r(a, v2). Applied then to b it gives r(a, b). Holds for every closed a and every b | `two_binder_applied` |
| 2 | If a is the dangling path `body.arg1`, the second application gives r(b, b). So closedness is needed in statement 1 | `capture_of_a_dangling_path` |
| 3 | The nested example of pp. 402–403, applied to a, gives r1(a, λv2. r2(v2, a)). The path `body.arg2.body.arg2` reaches through the inner lambda, and the inner binding is untouched | `nested_applied` |
| 4 | If the body holds the path `body.π` at position π, the result of application holds the argument at position π | `argument_reaches_its_path` |
| 5 | Applying a closed structure to a closed argument gives a closed structure. The paths bound by inner lambdas need no renumbering | `application_preserves_closedness` |
| 6 | A structure that sends every atom to an atom presents the identity or a constant function | `atom_to_atom_presented` |
| 7 | No structure presents the successor on the natural numbers | `successor_not_presented` |
| 8 | On a domain with one element, the identity structure and the constant structure are distinct and have the same graph | `two_presentations_one_graph` |

"Closed" means that every quoted path is bound inside the structure. Both examples are closed (`examples_are_closed`), so statements 1, 3 and 5 are not vacuous.

## What the structures can and cannot express

This holds for the fragment fixed by the three examples: bodies built from constants, quoted paths, labelled sets and further lambda structures.

- **A structure is a template with holes.** Application puts the argument into the holes. Nothing is computed from the argument and no cases are distinguished.
- **Expressible.** The identity, constant functions, and functions that build a labelled set around the argument, such as x ↦ dog(x) or the curried x ↦ y ↦ r(x, y).
- **Not expressible.** Any function whose value depends on which argument it gets, other than by containing it. For Ind → Ind that leaves only the identity and the constants (statement 6). The successor is excluded (statement 7), and so is a swap of two individuals.
- **Relation to the joint model** in [COOPER_JOINT_MODEL_2026-11-27](../COOPER_JOINT_MODEL_2026-11-27). By inspection, not proved: each hand-chosen function of the joint model agrees with a template of this kind on its intended arguments. The domains differ. A template applies to every input, whereas the joint model's empty function has no arguments and its record identities have a domain fixed by the order. The structures add the constant functions, which the joint model lacks. They still fall short of all set-theoretic functions, since there are only countably many finite structures over a countable stock of atoms.

## Choices and limits

- A labelled set is a list of fields with first-match lookup. No statement depends on field order. Flavours and indexed fields (p. 398) are not modelled.
- Application is untyped. It does not check that the argument witnesses the type in the `lambda` field.
- Closedness checks that a quoted path is a suffix of its position. It does not check that the binder found there is a lambda structure. A structure with a `body` field and no `lambda` field can therefore count as closed. A stricter test, which requires the path to start at a node with both fields, also fits the three printed examples. The examples do not decide between the two.
- The complication for record arguments announced on p. 402 is not modelled.

## Not done

- No translation from the λ-notation to structures, and so no general β-theorem. Statements 1 and 3 are the two instances.
- Bodies with projection or application, as in λr:[x:Ind]. run(r.x) in the main text, are outside the fragment. With them more is expressible. The count of presentations stays countable if the atoms are countable.
- An independent review of 9 December 2026 rebuilt the file and confirmed the three examples under the reconstructed rule. Its qualifications are entered above: the stricter binding test, the difference in domains from the joint model, and the countable stock of atoms.
- This study is not listed in the Atlas site.
