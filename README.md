# WO proof-theoretic ordinals in Lean

[简体中文](README.zh-CN.md) · [Combined theorems](OrdinalPTO.lean) · [Verification](verification/README.md)

This project uses Lean 4 to compare the order types of generated notation systems with the WO proof-theoretic ordinals of formal theories. The WO ordinal of a theory is the supremum of the order types of computable well-orders for which the theory proves the corresponding well-ordering sentence.

The [comparison theorem](OrdinalPTO.lean#L34) and [finite Gap theorem](OrdinalPTO.lean#L46) give

$$
\operatorname{otp}(0\text{-Y}) = \operatorname{otp}(\mathrm{BMS})
< \operatorname{otp}(\mathrm{TBMS})
< \operatorname{otp}(1\text{-Y})
< |G_1|_{\mathrm{WO}}
< \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}}).
$$

## Weak Π²₀-TR₀ in 1-Y

The [exact theorem](OneYTruth/WeakTR.lean#L44) identifies the WO ordinal of weak Π²₀-TR₀ with the rank of a single generated 1-Y expression. The result holds with and without a global well-order of the reals.

$$
|W|_{\mathrm{WO}}=|W^-|_{\mathrm{WO}}
=\rho_{1\text{-Y}}([1,3,4,2,5,8,10,4,9,14,17,10]).
$$

In [these two theories](OneYTruth/WeakTR/Source.lean#L100), a real codes a well-order on a subset of the natural numbers. Each recursion stage produces a class of reals. Stage formulas may quantify over numbers and reals and use existing class parameters. They have no class quantifiers.

The [upper bound](OneYTruth/WeakTR.lean#L16) places the order type of each provable well-order strictly below the rank of some term of the fundamental sequence. The [lower bound](OneYTruth/WeakTR.lean#L30) gives, for each fixed external index, a provable well-order of type strictly above the rank of that term. See the [proof guide](verification/WeakTR.md) and [axiom checks](verification/WeakTR.txt).

## Integer points of 1-Y

Let $a$ be the ordinal height of the distinguished old model. For each positive integer $n$, set $c=a\cdot n$. The [integer-point theorem](OneYTruth/BareGap/Exact.lean#L31) identifies two WO ordinals with the rank of the **individual** 1-Y expression $[1,n+2]$.

$$
|N_n^-|_{\mathrm{WO}}=|N_n^+|_{\mathrm{WO}}
=\rho_{1\text{-Y}}([1,n+2]),\qquad
\sup_{n\ge 1}|N_n^+|_{\mathrm{WO}}=\operatorname{otp}(1\text{-Y}).
$$

The global theory $N_n^+$ has the set $D_c$ and a history with satisfaction tables at all levels strictly below $c$. The shorthand “$a\cdot n+1$” refers to the availability of $D_c$. There is no requirement for a truth table at $c$. The local theory $N_n^-$ uses shorter histories and reduces to the base theory for one block. The ranks for one, two and three blocks are those of `[1,3]`, `[1,4]` and `[1,5]` in **1-Y**.

See the [combined theorem](OrdinalPTO.lean#L55) and [proof guide](verification/BareGap.md) for the cutoff convention, both bounds and verification commands.

## Finite thin Gap theories

For every positive integer k, the WO ordinal of Gₖ is strictly below the order type of weak ω-Y. The supremum of these ordinals is

$$
\sup_{k\ge 1}|G_k|_{\mathrm{WO}}
= \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}}).
$$

| Result | Lean theorem |
| --- | --- |
| The WO ordinal of G₁ strictly exceeds the order type of 1-Y | [`one_y_lt_G1`](OneYTruth/Gap/GOne.lean#L38) |
| For each k ≥ 1, the WO ordinal of Gₖ is bounded by the rank of `[1,k+4]` and strictly below weak ω-Y | [`dimension_bounds`](OneYTruth/Gap/Conventions.lean#L73) |
| The supremum over all positive finite dimensions equals the order type of weak ω-Y | [`positive_sup`](OneYTruth/Gap/Conventions.lean#L65) |

Here 1-Y and weak ω-Y use the lexicographic orders of the standard generated expressions. Weak ω-Y uses exact integers and no extraction. The [first-order theories](OneYTruth/Gap/Original.lean#L25) include outer exhaustion. The [indexing convention](OneYTruth/Gap/Conventions.lean#L63) assigns `pto 0` to G₁. The supremum is taken over the theories separately.

The [strict lower bound](OneYTruth/Gap/GOne.lean#L22) uses a well-order whose comparison program has no unbounded search. G₁ proves its WO sentence. The [proof guide](verification/Gap.md) explains the construction, the two directions of the supremum proof and the precise WO convention.

## Exact results over arithmetic

The [combined equality theorem](OrdinalPTO.lean#L17) and its [stronger WO convention](OrdinalPTO.lean#L25) use the same four external schemes. Each row gives the axioms added to the common base.

| Generated order | Additional axioms | Lean theorem |
| --- | --- | --- |
| Ordinary self-iterated TBMS | Finite towers of reflection with static levels, one sentence for each positive depth | [`exact_wo_pto`](TBMS/PTO.lean#L19) |
| 1-Y | Root-indexed reflection pairs | [`oneY_pto`, first conjunct](OneYTruth/ACA.lean#L22) |
| 1-Y | Geometric descent | [`oneY_pto`, second conjunct](OneYTruth/ACA.lean#L22) |
| Weak ω-Y | Finite-band reflection over all finite key lengths | [`omega_exact`](OneYTruth/OmegaPTO.lean#L30) |

For **TBMS**, the order type is also the supremum of the finite fair iterates starting at ω and the [least strict closure point above ω](TBMS/PTO.lean#L51).

For **weak ω-Y**, the [strict descendants of each seed](OneYTruth/OmegaPTO.lean#L24) `[1,D+2]` for D ≥ 1 have the WO-PTO of the scheme with key length D−1. In particular, the [rank of `[1,4]`](OneYTruth/OmegaPTO.lean#L40) is the entire order type of 1-Y. The last strict inequality in the comparison follows because this seed belongs to the generated ω-Y order.

## Build and verify

Use Lean **4.33.1** via the pinned [toolchain](lean-toolchain).

```sh
git clone https://github.com/Phyrion1343/WO-PTO-Lean.git
cd WO-PTO-Lean
lake exe cache get
lake build
lake env lean OrdinalPTO.lean
lake env lean --run Replay.lean --local OrdinalPTO
```

`lake exe cache get` fetches the optional Mathlib cache. The first build needs network access for the pinned dependencies. The repository contains all project-specific modules used by the combined entry point. No sibling checkout is required. To build just one entry, use `lake build TBMS.PTO`, `lake build OneYTruth.ACA`, `lake build OneYTruth.OmegaPTO`, `lake build OneYTruth.Gap`, `lake build OneYTruth.BareGap` or `lake build OneYTruth.WeakTR`. See the [Gap checks](verification/Gap.md#verification) for separate replay commands.

## Arithmetic WO conventions

[WO-PTO](OneYTruth/PairPTO.lean#L95) is the supremum of the order types of genuine [computable well-orders](OneYTruth/PairPTO/Presentation.lean) for which the theory proves the WO sentence about the same program. The [base calculus](OneYTruth/ACA/Derived.lean#L19) is a two-sorted presentation of ACA₀ with program relation symbols. Its WO sentence expresses induction over sets. The [strong convention](OneYTruth/ACA/Strong.lean#L20) also requires internal proofs of total Boolean comparison and strict linearity.

The arithmetic schemes are indexed externally. The proofs establish equalities of suprema. Eliminating auxiliary true arithmetic can change the program while preserving a lower bound on its order type. The results do not assert a fixed-program equivalence in ACA₀ for every fragment, a formal conservativity translation to a different calculus, or an identification with Z₂ or Z₃.

## Sources and credit

This project builds on the [0-Y](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean), [1-Y](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) and [ω-Y](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) formalizations. See [the dependency manifest](lake-manifest.json) for the pinned revisions of [YesMetaZFC](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean), [lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Phyrion1343 maintains the project. OpenAI Codex provided substantial assistance with the proofs, Lean implementation, verification and documentation. Project sources are licensed under [Apache 2.0](LICENSE). External dependencies retain their own terms.

