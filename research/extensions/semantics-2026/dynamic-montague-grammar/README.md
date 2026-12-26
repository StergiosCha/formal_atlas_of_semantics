# How dynamic meanings carry reference forward

Formal Atlas of Semantics · Stergios Chatzikyriakidis

Two expressions can agree in truth conditions yet leave different possibilities for the next pronoun. What information must an update preserve?

## Sources

- Groenendijk and Stokhof (1990), Dynamic Montague Grammar

## Meaning and continuation

The shallow fragment reconstructs state switching, dynamic binding and translations of example sentences. Its PTQ comparison preserves truth conditions while separating meanings that behave differently when a pronoun follows. Some named operator laws hold by computation. They are checks on the representation, not independent metatheorems.

- [Binding across a dynamic conjunction](DmgProofs.v) (`binding`)
- [Same truth conditions, different continuations](DmgProofs.v) (`ptq_bridge`)

## Scope and source choices

Truth values are propositions, so results needing classical reasoning carry explicit double-negation or stability premises. The dynamic-universal separation concerns relational update expressibility. The separate DmgBridge.v imports the existing DPL core and depends on classical logic and dependent functional extensionality. The core proof file is separate.

- [A universal beyond relational updates](DmgProofs.v) (`extended_dynamics`)
- [Check the embedding into dynamic predicate logic](DmgBridge.v) (`dpl_embedding`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
