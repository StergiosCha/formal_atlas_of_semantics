# How many arguments does coordinated object raising bind, and in what order?

## Question

Can one rule recover both examples of coordinated raised objects, including which participant occupies each argument slot?

## Sources and fragments

Daisuke Bekki and Ai Kawazoe, *Implementing Variable Vectors in a CCG Parser* (2016), LACL, pp. 52–67. Section 1.1, pp. 52–54, gives raising (1), vector coordination (2), direct objects (3) and indirect objects (4). Section 1.2, p. 54, Definition 1, motivates expanding a vector against its syntactic category. The lightblue implementation described later also works with category variables during parsing.

## Objects

The input is a resolved CCG category built from S, NP, and directional slashes, together with a typed term for each conjunct. Our Rocq term language has typed variable references, abstraction, application, the two names and propositional conjunction. An environment interprets the free variables. The checked examples use John and Mary as the entity domain.

## Maps and relations

Both slash directions take the denotation of the argument first. Following successive result categories computes the argument types in order. At each slash the compiler creates a binder and applies both conjuncts to that variable. At S it emits conjunction. Ending at NP makes the compiler return no term. A second interpretation computes Partee and Rooth's meet on the corresponding simple type. The proposed comparison asks whether both outputs agree after applying all their arguments, for every environment.

## Proposed statements

Characterize accepted categories by their truth-ending simple types. For each accepted category, require successful generation of a typed term and agreement with generalized meet for every pair of input terms, including terms with free variables. The comparison quantifies over the entity domain and the interpretation of both names.

## Evidence

For the two raised names, example (3) computes a predicate argument followed by a subject. Example (4) computes a predicate, a direct object and a subject. Evaluation gives the paper’s two displayed readings for every relation of the appropriate type on the test domain. Exchanging the last two arguments in (4) changes truth in a finite model even though their types and the arity agree. The direct-object derivation also agrees with generalized meet on an arbitrary transitive relation on the test domain.

## Limits

The paper's variable vectors bind successive arguments, some of which are themselves functions. Chatzikyriakidis and Luo's participant vectors hold individuals. The comparison evaluates the resolved coordination rule. Category inference, the full lightblue parser, the quantifier entries (5), and beta-normalization of arbitrary syntax are outside this checkpoint.

## Verification

From the repository root, run `python3 research/extensions/coordination/check.py` with Rocq 8.20.1. The examples and formation definitions compile. The general statements in this file await proof.

[Kernel check and assumption reports](verification.txt)
