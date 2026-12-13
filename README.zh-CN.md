# WO 证明论序数的 Lean 形式化

[English](README.md) · [统一定理](OrdinalPTO.lean) · [核验记录](verification/README.md)

本仓库用 Lean 4 研究序数记号系统与形式理论之间的对应。每项精确等式都把一个生成序的序型与相应理论能证明良序的可计算关系的序型上确界联系起来。

[统一比较定理](OrdinalPTO.lean#L33) 直接使用各系统的生成序，得到

$$
\operatorname{otp}(0\text{-Y}) = \operatorname{otp}(\mathrm{BMS})
< \operatorname{otp}(\mathrm{TBMS})
< \operatorname{otp}(1\text{-Y})
< \operatorname{otp}(\omega\text{-Y}_{\mathrm{weak}}).
$$

## 精确等式

目前收录普通自迭代行高 TBMS、1-Y 的两种公理模式，以及无提取的弱岩浆 ω-Y。

[主定理](OrdinalPTO.lean#L16) 和[加强 WO 要求的版本](OrdinalPTO.lean#L24) 给出相同的四个等号。下表列出在共同基底上加入的外部公理模式。

| 生成序 | 附加公理 | Lean 定理 |
| --- | --- | --- |
| [TBMS](docs/TBMS.zh-CN.md) | 静态级别正图反射塔，每个正整数深度各一条 | [`exact_wo_pto`](TBMS/PTO.lean#L19) |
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

`lake exe cache get` 用于获取 Mathlib 缓存，可选。首次构建需要联网获取锁定版本的外部依赖。项目自身的源码已经合并，无需在同级目录放置其他仓库。单独构建时可选用 `lake build TBMS.PTO`、`lake build OneYTruth.ACA` 或 `lake build OneYTruth.OmegaPTO`。

## 结论范围

[WO-PTO](OneYTruth/PairPTO.lean#L95) 取[实际可计算良序](OneYTruth/PairPTO/Presentation.lean)的序型上确界，要求理论对同一程序编号的 WO 句子有有限推导。[基底](OneYTruth/ACA/Derived.lean#L19) 是带程序关系符号的双类 ACA₀，WO 句子表示对所有集合的超限归纳。[加强版本](OneYTruth/ACA/Strong.lean#L20) 还要求在理论内部证明比较程序总是返回布尔值，且定义严格线序。

深度、层数和键长都在理论外取值。消去辅助真算术时允许更换比较程序，同时保留所需的序型下界。总等号不蕴含每一层在 ACA₀ 内对固定程序编号的双向等价。这里未另行形式化向其他教科书演算的保守性翻译，也未断言和 Z₂ 或 Z₃ 的等价。

## 来源与致谢

本工作沿用 [0-Y](https://github.com/Phyrion1343/0Y-Well-Ordering-Lean)、[1-Y](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean) 和 [ω-Y](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean) 的形式化。外部依赖包括 [YesMetaZFC](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean)、[lean-constructible-universe](https://github.com/05-02-07/lean-constructible-universe) 和 [Mathlib](https://github.com/leanprover-community/mathlib4)，精确版本见[依赖清单](lake-manifest.json)。

项目由 Phyrion1343 维护。OpenAI Codex 在证明推导、Lean 形式化、核验和文档编写中提供了大量协助。项目源码采用 [Apache 2.0](LICENSE)，外部依赖沿用各自的许可条款。

