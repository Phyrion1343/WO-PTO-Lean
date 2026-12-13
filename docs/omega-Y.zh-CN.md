# 弱岩浆 ω-Y 的精确 WO-PTO

[主入口](../OneYTruth/OmegaPTO.lean) 的命名空间为 `OmegaY.PTO`。这里采用无提取的弱岩浆规则。

## 主结论

令 S_D = [1,D+2]，b_D 为从 S_D 出发至少展开一次所能到达的序列按字典序排列的序型。令 T_D 为 ACA₀ 加上外部公理模式 Fᵣ，键长为 D−1，r 遍历全部正整数。键按字典序比较并允许末尾有顶标记。

* 每个 D ≥ 1 都有 **b_D = |T_D|_WO**。
* 标准生成域的字典序型满足 **otp(ω-Y_weak) = sup_{D≥1} |T_D|_WO = |⋃_{D≥1} T_D|_WO**。

| 主入口中的定理 | 内容 |
| --- | --- |
| [seed_exact](../OneYTruth/OmegaPTO.lean#L20) | 每个种子秩的等式，两种 WO 口径 |
| [descendants_exact](../OneYTruth/OmegaPTO.lean#L24) | 直接以严格后裔上的字典序重述等式 |
| [omega_exact](../OneYTruth/OmegaPTO.lean#L30) 与 [omega_exact_strong](../OneYTruth/OmegaPTO.lean#L35) | 整个标准生成域、上确界及并理论 |
| [rank_calibration](../OneYTruth/OmegaPTO.lean#L40) | b₁ 是 1-Y 中 [1,3] 的秩，b₂ 是整个标准 1-Y 的序型 |
| [seed_jump](../OneYTruth/OmegaPTO.lean#L43) | 严格大于 b_D 的首个 ε 数仍严格小于 b_{D+1} |
| [fixed_fair_lub](../OneYTruth/OmegaPTO.lean#L46) 与 [fixed_fair_lt](../OneYTruth/OmegaPTO.lean#L49) | 每个公平序严格低于本层种子秩，取上确界后恰好达到它 |
| [primitive_presentation](../OneYTruth/OmegaPTO.lean#L51) | 给出逐层可计算的良序表示，比较程序不使用无界搜索 |
| [scheme_audit](../OneYTruth/OmegaPTO.lean#L55) | 编码句子在标准自然数和全体子集上的真值等价于可数良序上的反射条件 |

## 核对定义

* [Native](../OneYTruth/OmegaPTO/Native.lean) 直接使用无下一层提取的弱岩浆展开器及其字典序。`strict_descendants` 把实际严格可达域和种子秩联系起来。根自身不在严格后裔内。整体序型只取标准种子的生成域。
* [Bands](../OneYTruth/OmegaPTO/Bands.lean) 定义许可。键为非降元组，有限坐标不超过起点。同一带内向下封闭，所有带共享起始两点。反射时前缀固定，内图和更早的端点模板随新图重读。固定有限图上只有有限个可用带和模板，所以可以一次要求保留全部真原子。
* [FormulaClause](../OneYTruth/OmegaPTO/FormulaClause.lean) 写出算术部分。[FormulaSecond](../OneYTruth/OmegaPTO/FormulaSecond.lean) 量化序和关系的编码，加入良基归纳要求。[FormulaAudit](../OneYTruth/OmegaPTO/FormulaAudit.lean) 给出标准语义双向验证。[Theory](../OneYTruth/OmegaPTO/Theory.lean) 的 `theoryAt K` 对应 T_{K+1} 的附加公理集，`scheme K n` 对应 r=n+1。[FairSumMembership](../OneYTruth/OmegaPTO/FairSumMembership.lean) 证明固定维数和并理论的附加公理编码都能原始递归判定。
* [Presentation](../OneYTruth/PairPTO/Presentation.lean) 要求具体程序确实计算自然数上的良序。[woPTO](../OneYTruth/PairPTO.lean#L95) 取具有有限推导的这些良序的序型上确界。[aca₀](../OneYTruth/ACA/Derived.lean#L19) 使用关系上的集合归纳句，[strongBase](../OneYTruth/ACA/Strong.lean#L23) 还要求在理论内证明比较程序给出布尔输出并定义严格线序。

## 两个方向的证明

1. [StaticUpper](../OneYTruth/OmegaPTO/StaticUpper.lean) 用有限带模型标注整张山脉。固定首个复制次数 n 后，首子的秩严格低于相应 n+3 带的最小见证序型。对首子取上确界得到 b_{K+1} ≤ scale K。
2. [ZeroNativeRank](../OneYTruth/OmegaPTO/ZeroNativeRank.lean) 单独完成 K=0。K>0 时，[TableBound](../OneYTruth/OmegaPTO/TableBound.lean) 要求先固定一个首子，再模拟任意有限的表格更新和标记下降。[RowStep](../OneYTruth/OmegaPTO/RowStep.lean) 把内部切割落实为实际展开。[TableRounds](../OneYTruth/OmegaPTO/TableRounds.lean) 完成至多三次辅助切割，[RowPayment](../OneYTruth/OmegaPTO/RowPayment.lean) 处理最后一次更新。[HelperSupply](../OneYTruth/OmegaPTO/HelperSupply.lean) 在当前序列下方重新供给任意有限数量的辅助列。[HelperTravel](../OneYTruth/OmegaPTO/HelperTravel.lean) 和 [Seven](../OneYTruth/OmegaPTO/Seven.lean) 证明同一个首子可支持整个模拟，消去反向不等式的几何前提。
3. [FormulaLower](../OneYTruth/OmegaPTO/FormulaLower.lean) 在辅助算术真理基底上取得公平序的归纳推导。[Derived](../OneYTruth/ACA/Derived.lean) 的 `cofinal_proofs` 和强口径对应结果把它换成递归基底上序型至少一样大的可证良序。[ReflectionExact](../OneYTruth/OmegaPTO/ReflectionExact.lean) 在两种口径下均给出精确 PTO。[Final](../OneYTruth/OmegaPTO/Final.lean) 中参数化的结论在主入口由 `seven` 实际实例化。

## 适用范围

这里的 r 和 D 在理论外取值。把所有 r 合成理论内部的一个全称句会改变问题。[FairSumFragments](../OneYTruth/OmegaPTO/FairSumFragments.lean) 给出单个片段在递归基底上的上下界，逐句双向可推导性只在辅助算术真理基底上使用。结论没有把弱 ω-Y 与其他版本的展开规则等同，也没有给出它与 Z₃ 的等价。b₁ 的校准止于 1-Y 的 [1,3] 秩，未把 BMS 与 Z₂ 的独立校准当作前提。

[返回中文首页](../README.zh-CN.md) · [English](../README.md)
