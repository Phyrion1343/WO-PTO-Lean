# Verification record

Lean 4.33.1 was used for the combined check. Each entry below was compiled in the merged project, using locally installed copies of the pinned dependencies and previously compiled project dependencies. This was an incremental build. A clean build from a fresh checkout was not part of this run.

| Entry | Output |
| --- | --- |
| [TBMS.PTO](../TBMS/PTO.lean) | [17 axiom checks](TBMS.txt) |
| [OneYTruth.ACA](../OneYTruth/ACA.lean) | [3 axiom checks](OneY.txt) |
| [OneYTruth.OmegaPTO](../OneYTruth/OmegaPTO.lean) | [13 axiom checks](OmegaY.txt) |
| [OrdinalPTO](../OrdinalPTO.lean) | [7 axiom checks](OrdinalPTO.txt) |
| [Joint kernel replay](../Replay.lean) | [Replay output](replay.txt) |

All listed theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The [replay program](../Replay.lean) reads the combined module and the transitive closure of the local imports in the five source namespaces. It loads the external dependencies separately, rejects local axiom declarations and direct uses of `sorryAx`, and checks for inconsistent duplicate declarations. It then runs Lean's `Environment.replay` and looks up the type of each safe, total declaration in the resulting kernel environment.

The run found 1,457 modules and 30,308 unique declarations. The kernel replay excludes 150 unsafe or partial declarations, including compiler-generated runtime helpers. The axiom reports record the logical dependencies of the entry theorems. These checks establish the formal statements under the definitions in the source. The mapping to the intended mathematical systems can be reviewed separately in the [theorem index](../README.md).

To reproduce after building the project, run the following from the project root.

```sh
lake env lean TBMS/PTO.lean
lake env lean OneYTruth/ACA.lean
lake env lean OneYTruth/OmegaPTO.lean
lake env lean OrdinalPTO.lean
lake env lean --run Replay.lean --local OrdinalPTO
```

