# When a plurality requirement waits until later

Formal Atlas of Semantics · Stergios Chatzikyriakidis

When can we check a plurality condition at the end of a discourse without remembering which indefinite introduced it?

## Sources

- Henderson (2014), Dependent indefinites and their post-suppositions

## Delayed tests

The indexed and index-free semantics coincide under fresh, nonrepeated post-suppositions and inhabited input. Explicit countermodels show why the conditions matter. Functional thematic roles explain a separate obstruction to local plurality.

- [When pending tests can be eliminated](PostsupProofs.v) (`index_elimination`)
- [Why a functional event role blocks a local reading](PostsupProofs.v) (`theta_blocks_plurality`)

## Counting and scope

The numeral bridge distinguishes the number of values from the number of assignments. The development covers basic overlined conditions and a one-sorted fragment. It is connected to the Atlas numeral core, not to DPL. The repeated-test finding uses the set-union reading printed in Appendix A.

- [Counting values rather than assignments](PostsupProofs.v) (`numeral_bridge`)

## Reproduce the checks

From this directory in the full Atlas checkout, run the following with Rocq 8.20.1.

```sh
bash check.sh
```

The build uses temporary directories. The [verification log](verification.txt) identifies the checked source files by SHA-256. The hypotheses in each statement still apply.
