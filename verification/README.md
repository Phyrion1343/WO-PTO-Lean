# Verification record

The combined check on 2026-12-14 used Lean 4.33.1 and included both finite Gap results. Each entry below was compiled in the merged project, using locally installed copies of the pinned dependencies and previously compiled project dependencies. This was an incremental build. A clean build from a fresh checkout was not part of this run.

| Entry | Output |
| --- | --- |
| [TBMS.PTO](../TBMS/PTO.lean) | [17 axiom checks](TBMS.txt) |
| [OneYTruth.ACA](../OneYTruth/ACA.lean) | [3 axiom checks](OneY.txt) |
| [OneYTruth.OmegaPTO](../OneYTruth/OmegaPTO.lean) | [13 axiom checks](OmegaY.txt) |
| [OneYTruth.Gap](../OneYTruth/Gap.lean) | [293 axiom checks](GapAxioms.txt) and [separate Gap replay](Gap.md#verification) |
| [OrdinalPTO](../OrdinalPTO.lean) | [8 axiom checks](OrdinalPTO.txt) |
| [Joint kernel replay](../Replay.lean) | [Replay output](replay.txt) |

The axiom reports list only `propext`, `Classical.choice` and `Quot.sound` or subsets of them. The [combined Gap theorem](../OrdinalPTO.lean#L45) covers the strict lower bound for G₁, strict upper bounds in all positive finite dimensions and the equality of the supremum with weak ω-Y.

The [replay program](../Replay.lean) reads the combined module and the transitive closure of the local imports in the project namespaces selected by `--local`. It loads the external dependencies separately, rejects local axiom declarations and direct uses of `sorryAx`, and checks for inconsistent duplicate declarations. It then runs Lean's `Environment.replay` and looks up the type of each safe, total declaration in the resulting kernel environment.

The combined run found 1,955 modules and 46,443 unique declarations. The kernel replay checked 46,230 safe, total declarations and excluded 213 unsafe or partial declarations, including compiler-generated runtime helpers. The counts for the separate Gap run overlap with these totals. The axiom reports record the logical dependencies of the entry theorems. These checks establish the formal statements under the definitions in the source. The mapping to the intended mathematical systems can be reviewed separately in the [theorem index](../README.md).

To reproduce after building the project, run the following from the project root.

```sh
lake env lean TBMS/PTO.lean
lake env lean OneYTruth/ACA.lean
lake env lean OneYTruth/OmegaPTO.lean
lake env lean OneYTruth/Gap.lean
lake env lean OrdinalPTO.lean
lake env lean --run Replay.lean --local OrdinalPTO
```

