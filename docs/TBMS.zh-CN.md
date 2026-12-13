# 普通 TBMS 的精确 WO-PTO

[主入口](../TBMS/PTO.lean) 的命名空间为 `TBMS.PTO`。这里采用普通自迭代行高版本。

## 结论

令 A₀ 为自然数的通常顺序，A_{d+1} 为以 A_d 为静态级别的公平生成序。令 H_d 断言从自然数序出发存在 d 层连续的静态正图反射良序见证。T 是 ACA₀ 加上所有正整数 d 对应的 H_d，深度在理论外取值。

**otp(TBMS) = |T|_WO = sup_d otp(A_d) = sup_{d≥1} |ACA₀ + H_d|_WO。**

Lean 还直接比较了生成矩阵和生成序列上的顺序，得到 **otp(0-Y) = otp(BMS) < otp(TBMS) < otp(1-Y)**。这个比较没有使用 BMS 与 Z₂ 的校准，也没有使用 TBMS 对应某个具体 1-Y 节点的猜想。

| 总入口 | 形式化内容 |
| --- | --- |
| [native_delta](../TBMS/PTO.lean#L16) | 标准生成域字典序型等于公平塔的上确界 δ |
| [exact_wo_pto](../TBMS/PTO.lean#L19) | 在递归表示的 ACA₀ 上加入外部模式，按程序对应的全体集合归纳句计算 WO-PTO |
| [exact_wo_pto_strong](../TBMS/PTO.lean#L23) | 同一结论，另要求对象理论证明程序总性、布尔输出和严格线序性 |
| [exact_sup](../TBMS/PTO.lean#L27) 与 [finite_sup](../TBMS/PTO.lean#L41) | 公平序型上确界和单公理扩张的 WO-PTO 上确界 |
| [bms_tbms_oneY](../TBMS/PTO.lean#L30) 与 [zeroY_tbms](../TBMS/PTO.lean#L34) | 直接使用生成 BMS 矩阵、0-Y 和 1-Y 的序关系 |
| [strict_bounds](../TBMS/PTO.lean#L37) | 独立证明 1-Y 中 [1,3] 的秩严格小于 TBMS |
| [epsilon](../TBMS/PTO.lean#L45) 与 [least_closed](../TBMS/PTO.lean#L51) | ω^δ = δ，且 δ 是 ω 以上满足严格闭包条件的最小序数 |

## 定义检查

1. [Native](../TBMS/Native.lean) 用有限嵌套表达式存列和高度。`fs` 按末列删除、后继复制、递归截短分支，`tower` 逐次应用 `liftHeight`。[Stages](../TBMS/Stages.lean) 用从总极限向下的非空有限可达性定义标准域。[WellOrdering](../TBMS/WellOrdering.lean) 证明实际递归比较良序且等价于非空展开可达性。[Ranks](../TBMS/PTO/Ranks.lean) 证明每个标准式的展开秩等于其在字典序中的位置。
2. [Levels](../TBMS/PTO/Levels.lean) 的 `Static` 给出发送点以前的复制见证。级别不随列移动，内部事实保持，回接端点要求级别严格低于付款级别。对于有限级别集合，保留全部真原子就足够覆盖指定的有限表。把同级传递性列为公理条件。
3. [FormulaClause](../TBMS/PTO/FormulaClause.lean) 与 [FormulaTower](../TBMS/PTO/FormulaTower.lean) 把条件写成双类语言的句子。`scheme n` 对应 H_{n+1}，`theory` 是这些句子的值域。[FormulaAudit](../TBMS/PTO/FormulaAudit.lean) 的 `scheme_audit` 证明标准自然数和全体子集上的满足关系恰好等价于逐层见证条件。[FormulaPR](../TBMS/PTO/FormulaPR.lean) 证明句子编号函数与新增公理代码的成员判定均为原始递归。
4. [Calibration](../OneYTruth/PairPTO/Calibration.lean) 的 `spectrum` 计算可证明的真实可计算良序的序型集合。`woPTO` 取其上确界。[Derived](../OneYTruth/ACA/Derived.lean) 指定程序语言的递归基底 `aca₀`，第二种口径见 [Strong](../OneYTruth/ACA/Strong.lean)。

## 证明导读

**公平序与 1-Y 上界。** [FairStage](../TBMS/PTO/FairStage.lean) 每次只做一步弱化和传递闭包。旧事实始终保留，有限推导最终会同时出现。[FairWitness](../TBMS/PTO/FairWitness.lean) 验证公平序自身满足反射条件，[FairEmbed](../TBMS/PTO/FairEmbed.lean) 把它嵌入任意见证。[Ceiling](../TBMS/PTO/Ceiling.lean) 在已有 1-Y 单移动参数的见证里冻结级别，得到严格上界。[Tower](../TBMS/PTO/Tower.lean) 据此证明所有有限迭代都良序。[TowerClosure](../TBMS/PTO/TowerClosure.lean) 中的严格闭包针对自然数上给出的良序。

**TBMS 上界。** [Frame](../TBMS/PTO/Frame.lean) 和 [Transport](../TBMS/PTO/Transport.lean) 把静态反射见证用于实际的有限行段矩阵。[Upper](../TBMS/PTO/Upper.lean) 以 (Θ+2) 乘末列标签的位置，再加末列高度的后继作为度量。复制时标签严格降低，极限截高时允许标签不变，高度严格降低。[NativeUpper](../TBMS/PTO/NativeUpper.lean) 将单层上界逐次用于原生种子。

**TBMS 下界。** [Landing](../TBMS/PTO/Landing.lean) 在真正的末列上完成指定祖先的付款准备。[SplitColumns](../TBMS/PTO/SplitColumns.lean) 证明随后一次复制可保留原前缀、运走右支、在严格较低行回接端点。[Table](../TBMS/PTO/Table.lean) 中第 q 个级别用从零计数的偏移 2+ord(q) 表示。每个语义点带一个紧邻随从。每次准备事件消耗一个助手，另留一个用于更换标记。[Ready](../TBMS/PTO/Ready.lean) 给出初始状态、补给和改标，[Advance](../TBMS/PTO/Advance.lean) 实现每步推进。[FairDescent](../TBMS/PTO/FairDescent.lean) 在请求更小点之后选择所需的有限助手数，从固定种子得到秩下界。

**直接比较 BMS。** [MatrixMeasure](../TBMS/PTO/MatrixMeasure.lean) 给任意有限高度种子同一严格界。[MatrixDescent](../TBMS/PTO/MatrixDescent.lean) 直接使用上游生成矩阵的真展开序。[MatrixLex](../TBMS/PTO/MatrixLex.lean) 证明其等于补零字典序，并接到已有的 0-Y 序同构。

**公理系统。** [FormulaUpper](../TBMS/PTO/FormulaUpper.lean) 利用有限证明只涉及有限多个深度给出上界。[FormulaLower](../TBMS/PTO/FormulaLower.lean) 处理非标准模型中的可定义嵌入。[FormulaDescent](../TBMS/PTO/FormulaDescent.lean) 在辅助真算术基底上证明同一程序的 H_{d+1} 与 WO(A_{d+1}) 双向推导。消去真算术时可以换成序型更大的良序程序。[FormulaExact](../TBMS/PTO/FormulaExact.lean) 用所得共尾性直接证明整个外部模式的两个 WO-PTO 等号。[Fragments](../TBMS/PTO/Fragments.lean) 把每个单公理扩张的 WO-PTO 夹在相应公平序型与严格高于它的首个 ε 数之间，再取上确界。

## 范围

逐层同一程序的双向推导只在辅助真算术基底上核验。对递归基底 ACA₀ 已证明较深公理推出较浅公理、各单公理扩张的上下界及整个模式的精确等号。这里没有声称在 ACA₀ 内完成逐层同一程序的等价证明，也没有把所有深度改成理论内部的一条全称句。没有断言与某个命名理论互相可证，或 TBMS 等于特定的 1-Y 字面节点。结论针对普通自迭代行高的 TBMS，不涵盖 BTBMS、Bubby3 等变体。

[返回中文首页](../README.zh-CN.md) · [English](../README.md)
