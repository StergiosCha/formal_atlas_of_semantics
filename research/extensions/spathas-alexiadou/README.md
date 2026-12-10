# Proportional nominal measurement in Greek

Giorgos Spathas and Artemis Alexiadou (2023), *On the source of proportionality in nominal measurement: evidence from Greek*, Glossa 8(1), pp. 1–53. This Formal Atlas of Semantics study compares the authors’ three percentage readings and derives the partitive denominator from the domain of measurement. [Published paper](https://doi.org/10.16995/glossa.5862) · [Read the full Atlas report and open each proof](https://salmon-meadow-0d05c8710.5.azurestaticapps.net/#/extensions/spathas-alexiadou)

[MeasurementScale.v](MeasurementScale.v) defines degree intervals and measurement over finite populations using the Atlas scale and quantifier modules. [SA_Measurement.v](SA_Measurement.v) gives the lexical entries, twelve general statements and thirteen closed examples. [SA_Proofs.v](SA_Proofs.v) proves those statements.

## Reproduce

With Python 3 and Rocq 8.20.1, run this from the repository root.

```sh
python3 research/extensions/spathas-alexiadou/check.py --check
```

The script builds in a temporary directory using the two Atlas modules from this checkout. It prints the full statements and checks global assumptions for all twelve theorems and thirteen examples. It runs the independent kernel checker on the imported development. The [verification log](verification.txt) includes source hashes and the complete kernel summary. The dependencies match those of the original research checkpoint at Atlas revision `908c5d8549e3e77f7caf544aa1b4d041bd5d94ca`.
