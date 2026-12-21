# WO 证明论序数的 Lean 形式化

[English](README.md) · [统一定理](OrdinalPTO.lean) · [核验记录](verification/README.md)

本仓库用 Lean 4 比较序数记号系统的生成序型与形式理论的 WO 证明论序数。一个理论的 WO 证明论序数，是该理论能证明相应良序句的所有实际可计算良序的序型上确界。

由[统一比较定理](OrdinalPTO.lean#L34) 和[有限维 Gap 定理](OrdinalPTO.lean#L46) 得到

$$
\operatorname{otp}(0\text{-Y}) = \operatorname{otp}(\mathrm{BMS})
< \operatorname{otp}(\mathrm{TBMS})
< \operatorname{otp}(1\text{-Y})
< |G_1|_{\mathrm{WO}}
< \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}}).
$$

## 弱 Π²₀-TR₀ 在 1-Y 中的位置

[精确等式](OneYTruth/WeakTR.lean#L44)把弱 Π²₀-TR₀ 的 WO 证明论序数定位到一个具体的 1-Y 标准式。含实数全局良序公理的 $W$ 和去掉这条公理的 $W^-$ 都得到同一个秩。

$$
|W|_{\mathrm{WO}}=|W^-|_{\mathrm{WO}}
=\rho_{1\text{-Y}}([1,3,4,2,5,8,10,4,9,14,17,10]).
$$

[这里的弱递归](OneYTruth/WeakTR/Source.lean#L73)以实数编码的自然数子集上的良序为指标，每阶段产生一个实数类。阶段公式允许数和实数量词，可以使用已有类作为参数，不含类量词。

[上界](OneYTruth/WeakTR.lean#L16)表明，每个可证良序的程序所定义的序型都严格小于某个基本列项的秩。[下界](OneYTruth/WeakTR.lean#L30)表明，对每个外部固定的基本列下标，都有一个可证良序的程序，其序型严格超过对应项的秩。详见[证明导读](verification/WeakTR.md)和[公理检查](verification/WeakTR.txt)。

## 1-Y 的整数点

设 $a$ 为指定旧模型的序数高度。对每个正整数 $n$，令 $c=a\cdot n$。[整数点定理](OneYTruth/BareGap/Exact.lean#L31) 给出两个理论的 WO 证明论序数，精确到**每个** 1-Y 表达式 $[1,n+2]$ 的秩。

$$
|N_n^-|_{\mathrm{WO}}=|N_n^+|_{\mathrm{WO}}
=\rho_{1\text{-Y}}([1,n+2]),\qquad
\sup_{n\ge 1}|N_n^+|_{\mathrm{WO}}=\operatorname{otp}(1\text{-Y}).
$$

全局版 $N_n^+$ 要求能取到集合 $D_c$，并且在每个 $i<c$ 的层上都有满足表。简写中的“$a\cdot n+1$”表示能取到 $D_c$ 这一层，无需在 $c$ 处再给出满足表，也没有对证明论序数取后继。局部版 $N_n^-$ 只要求较短的历史，单块时就是基底理论。取一、二、三块时，依次对应 **1-Y** 中 `[1,3]`、`[1,4]`、`[1,5]` 的秩。

参见[统一定理](OrdinalPTO.lean#L55) 和[证明导读](verification/BareGap.md)，其中列出了截止约定、上下界和核验命令。

## 有限维 Gap 理论（thin Gap）

对每个正整数 k，Gₖ 的 WO 证明论序数都严格小于弱 ω-Y 的序型。对这些序数取上确界，恰好得到

$$
\sup_{k\ge 1}|G_k|_{\mathrm{WO}}
= \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}}).
$$

| 结论 | Lean 定理 |
| --- | --- |
| G₁ 的 WO 证明论序数严格大于 1-Y 的序型 | [`one_y_lt_G1`](OneYTruth/Gap/GOne.lean#L38) |
| 对每个 k ≥ 1，Gₖ 的 WO 证明论序数至多为种子 `[1,k+4]` 的秩，且严格小于弱 ω-Y 的序型 | [`dimension_bounds`](OneYTruth/Gap/Conventions.lean#L73) |
| 所有正整数维度的 WO 证明论序数的上确界等于弱 ω-Y 的序型 | [`positive_sup`](OneYTruth/Gap/Conventions.lean#L65) |

这里的 1-Y 和弱 ω-Y 都取标准生成式的字典序。弱 ω-Y 采用精确整数运算，无提取。[一阶理论 Gₖ](OneYTruth/Gap/Original.lean#L25) 保留外层穷尽公理，按[代码中的编号约定](OneYTruth/Gap/Conventions.lean#L63)，`pto 0` 对应 G₁。上式先分别计算各个理论的 WO 证明论序数，再取上确界。

[严格下界的证明](OneYTruth/Gap/GOne.lean#L22) 给出了一个序型严格超过 1-Y 的良序，其比较程序不含无界搜索，且 G₁ 能证明该程序对应的良序句。[证明导读](verification/Gap.md) 介绍了具体构造、上确界等式的两个方向及良序句的定义。

## 算术基底上的精确等式

[主定理](OrdinalPTO.lean#L17) 和[加强 WO 要求的版本](OrdinalPTO.lean#L25) 给出相同的四个等号。下表列出在共同基底上加入的外部公理模式。

| 生成序 | 附加公理 | Lean 定理 |
| --- | --- | --- |
| [普通自迭代行高 TBMS](docs/TBMS.zh-CN.md) | 静态级别正图反射塔，每个正整数深度各一条 | [`exact_wo_pto`](TBMS/PTO.lean#L19) |
| [1-Y](docs/1-Y.zh-CN.md) | 带根反射对 | [`oneY_pto` 的第一项](OneYTruth/ACA.lean#L22) |
| [1-Y](docs/1-Y.zh-CN.md) | 几何下降 | [`oneY_pto` 的第二项](OneYTruth/ACA.lean#L22) |
| [弱 ω-Y](docs/omega-Y.zh-CN.md) | 对所有有限键长取有限带反射公理的并 | [`omega_exact`](OneYTruth/OmegaPTO.lean#L30) |

**TBMS** 的序型也等于从 ω 出发的有限次公平迭代的上确界，是 [ω 以上满足严格闭包条件的最小序数](TBMS/PTO.lean#L51)。

**弱 ω-Y** 还得到[每个种子的精确等式](OneYTruth/OmegaPTO.lean#L24)。当 D ≥ 1 时，`[1,D+2]` 的严格后裔序型等于键长 D−1 的理论的 WO-PTO。其中 [`[1,4]` 的秩](OneYTruth/OmegaPTO.lean#L40) 恰好等于整个 1-Y 的序型。这个种子本身属于 ω-Y 生成域，因此 1-Y 的序型严格小于整个弱 ω-Y 的序型。

## 构建与核验

使用 [lean-toolchain](lean-toolchain) 指定的 Lean **4.33.1**。

```sh
git clone https://github.com/Phyrion1343/WO-PTO-Lean.git
cd WO-PTO-Lean
lake exe cache get
lake build
lake env lean OrdinalPTO.lean
lake env lean --run Replay.lean --local OrdinalPTO
```

`lake exe cache get` 用于获取 Mathlib 缓存，可选。首次构建需要联网获取锁定版本的外部依赖。项目自身的源码已经合并，无需在同级目录放置其他仓库。单独构建时可选用 `lake build TBMS.PTO`、`lake build OneYTruth.ACA`、`lake build OneYTruth.OmegaPTO`、`lake build OneYTruth.Gap`、`lake build OneYTruth.BareGap` 或 `lake build OneYTruth.WeakTR`。单独重放 Gap 证明的命令见[核验说明](verification/Gap.md#verification)。

## 算术基底上的良序约定

[WO-PTO](OneYTruth/PairPTO.lean#L95) 取[实际可计算良序](OneYTruth/PairPTO/Presentation.lean)的序型上确界，要求理论对同一程序编号的 WO 句子有有限推导。[基底](OneYTruth/ACA/Derived.lean#L19) 是带程序关系符号的双类 ACA₀，WO 句子表示对所有集合的超限归纳。[加强版本](OneYTruth/ACA/Strong.lean#L20) 还要求在理论内部证明比较程序总是返回布尔值，且定义严格线序。

深度、层数和键长都在理论外取值。消去辅助真算术时允许更换比较程序，同时保留所需的序型下界。总等号不蕴含每一层在 ACA₀ 内对固定程序编号的双向等价。这里未另行形式化向其他教科书演算的保守性翻译，也未断言和 Z₂ 或 Z₃ 的等价。

## 来源与致谢

本工作沿用 [0-Y](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean)、[1-Y](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) 和 [ω-Y](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) 的形式化。外部依赖包括 [YesMetaZFC](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean)、[lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe) 和 [Mathlib](https://github.com/leanprover-community/mathlib4)，精确版本见[依赖清单](lake-manifest.json)。

项目由 Phyrion1343 维护。OpenAI Codex 在证明推导、Lean 形式化、核验和文档编写中提供了大量协助。项目源码采用 [Apache 2.0](LICENSE)，外部依赖沿用各自的许可条款。

