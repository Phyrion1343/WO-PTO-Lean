# Verification record

The combined check on 2026-12-21 used Lean 4.33.1. It included weak Π²₀-TR₀, the integer points of 1-Y and the finite-dimensional Gap results. The new modules and the combined entry were compiled incrementally with locally installed copies of the pinned dependencies and previously compiled project modules. The separate reports for the earlier entries are retained from the previous verification. A fresh checkout build has not been tested.

| Entry | Output |
| --- | --- |
| [TBMS.PTO](../TBMS/PTO.lean) | [17 axiom checks](TBMS.txt) |
| [OneYTruth.ACA](../OneYTruth/ACA.lean) | [3 axiom checks](OneY.txt) |
| [OneYTruth.OmegaPTO](../OneYTruth/OmegaPTO.lean) | [13 axiom checks](OmegaY.txt) |
| [OneYTruth.Gap](../OneYTruth/Gap.lean) | [293 axiom checks](GapAxioms.txt) and [separate Gap replay](Gap.md#verification) |
| [OneYTruth.BareGap](../OneYTruth/BareGap.lean) | [7 axiom checks](BareGap.txt) and [proof guide](BareGap.md) |
| [OneYTruth.WeakTR](../OneYTruth/WeakTR.lean) | [10 axiom checks](WeakTR.txt) and [proof guide](WeakTR.md) |
| [OrdinalPTO](../OrdinalPTO.lean) | [10 axiom checks](OrdinalPTO.txt) |
| [Joint kernel replay](../Replay.lean) | [Replay output](replay.txt) |

The axiom reports list only `propext`, `Classical.choice` and `Quot.sound` or subsets of them. The [weak recursion theorem](../OrdinalPTO.lean#L64) gives the same 1-Y rank for both axiom sets. The [combined Gap theorem](../OrdinalPTO.lean#L46) covers the strict lower bound for G₁, strict upper bounds in all positive finite dimensions and the equality of the supremum with weak ω-Y.

The [replay program](../Replay.lean) reads the combined module and the transitive closure of the local imports in the project namespaces selected by `--local`. It loads the external dependencies separately, rejects local axiom declarations and direct uses of `sorryAx`, and checks for inconsistent duplicate declarations. It then runs Lean's `Environment.replay` and looks up the type of each safe, total declaration in the resulting kernel environment.

The combined run found 3,546 modules and 62,038 unique declarations. The kernel replay checked 61,795 safe, total declarations and excluded 243 unsafe or partial declarations, including compiler-generated runtime helpers. The counts for the separate Gap run overlap with these totals. The axiom reports record the logical dependencies of the entry theorems. These checks establish the formal statements under the definitions in the source. The mapping to the intended mathematical systems can be reviewed separately in the [theorem index](../README.md).

To reproduce after building the project, run the following from the project root.

```sh
lake env lean TBMS/PTO.lean
lake env lean OneYTruth/ACA.lean
lake env lean OneYTruth/OmegaPTO.lean
lake env lean OneYTruth/Gap.lean
lake env lean OneYTruth/BareGap.lean
lake env lean OneYTruth/WeakTR.lean
lake env lean OrdinalPTO.lean
lake env lean --run Replay.lean --local OrdinalPTO
```

