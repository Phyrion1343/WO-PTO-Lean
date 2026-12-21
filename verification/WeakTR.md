# Weak Π²₀-TR₀ and a single 1-Y rank

[Main theorem](../OneYTruth/WeakTR.lean#L44) · [Combined entry](../OrdinalPTO.lean#L64) · [Axiom report](WeakTR.txt) · [Joint replay](replay.txt)

Let $\theta=[1,3,4,2,5,8,10,4,9,14,17,10]$. Write $\rho(s)$ for the [order type of the strict initial segment](../OneYTruth/PairPTO/ActualOrdinal.lean#L22) below $s$ in the lexicographic order of generated 1-Y expressions. The theorem is

$$
|W|_{\mathrm{WO}}=|W^-|_{\mathrm{WO}}=\rho(\theta).
$$

The [path from the seed](../OneYTruth/WeakTR/Standard.lean#L60) shows that $\theta$ is generated from $[1,4]$. For every natural number $m$, the [actual 1-Y expansion](../OneYTruth/WeakTR/Theta.lean#L27) gives the prefix $[1,3,4,2,5,8,10,4]$ followed by $m+1$ copies of $[9,14,17]$. Write this word as $\theta[m]$. Its rank [increases strictly](../OneYTruth/WeakTR/Limit.lean#L10) with $m$ and [has supremum](../OneYTruth/WeakTR/Limit.lean#L44) $\rho(\theta)$.

## What the source theories prove

The language has three sorts for numbers, reals and classes on numbers paired with reals. The [axiom list](../OneYTruth/WeakTR/Source.lean#L100) includes arithmetic, induction on the natural order, set and class comprehension, and transfinite recursion. [Scheme formulas](../OneYTruth/WeakTR/Source.lean#L28) can use class parameters and quantify over numbers and reals. They have no class quantifiers.

Two reals code a domain of natural numbers and a strict relation on that domain. [Well-foundedness](../OneYTruth/WeakTR/Source.lean#L59) tests subsets available in the model's real sort. At each stage the [recursion axiom](../OneYTruth/WeakTR/Source.lean#L73) produces a class of reals using the [strictly earlier sections](../OneYTruth/WeakTR/Source.lean#L66) of its history. The Boolean parameter selects the [global well-ordering axiom for the reals](../OneYTruth/WeakTR/Source.lean#L98). It is present in $W$ and omitted in $W^-$.

A [presentation](../OneYTruth/PairPTO/Presentation.lean#L17) gives a program on paired natural numbers. Lean verifies externally that its comparison is total, Boolean and presents a well-order on the natural numbers. The [WO sentence](../OneYTruth/Gap/AuxArithmetic.lean#L97) expresses [induction over sets](../OneYTruth/ACA/Comprehension.lean#L104) for this particular program index. [Provability](../OneYTruth/WeakTR/Source.lean#L119) uses a finite classical tableau. The [WO ordinal](../OneYTruth/WeakTR/Spectrum.lean#L11) is the supremum of the order types of presentations whose WO sentences are provable.

The [inner model construction](../OneYTruth/WeakTR/Elimination.lean#L30) transfers WO proofs from $W$ to $W^-$. Together with inclusion of the axiom sets this yields [equivalence for each fixed program](../OneYTruth/WeakTR/Elimination.lean#L82). The scope of this equivalence is the displayed family of closed WO assertions.

## The two bounds

| Theorem | Quantifier order for either theory |
| --- | --- |
| [proof_below](../OneYTruth/WeakTR.lean#L16) | Given a proof of WO for $P$, there exists $m$ with $\operatorname{otp}(P)<\rho(\theta[m])$. |
| [cofinal_proofs](../OneYTruth/WeakTR.lean#L30) | For each externally fixed $m$, there exists a presentation $P$ with a proof of WO and $\rho(\theta[m])<\operatorname{otp}(P)$. |

In the first row the finite stage may depend on the proof. In the second row the proof and the program may depend on the stage. The two rows give equality of suprema. In particular, every individual provable presentation has order type strictly below the supremum.

### Upper bound

1. Transfer a given WO proof to $W^-$. [Flatten its recursion instances](../OneYTruth/WeakTR/FlatProof.lean#L90) and retain a finite list of requests along with the finite bounds used by [the proof](../OneYTruth/WeakTR/Setup.lean#L76).
2. [Prepare the entries](../OneYTruth/WeakTR/Chain.lean#L52) in an actual generated descendant of a fundamental-sequence term. The number of entries and the extra chain length are fixed before the subsequent requests. [Register the requests](../OneYTruth/WeakTR/CompleteBook.lean#L45) and [implement a recursion instance](../OneYTruth/WeakTR/WeakUpper.lean#L82) with transport, publication and reading of the earlier sections.
3. The [ordinal estimate](../OneYTruth/WeakTR/Readout.lean#L59) bounds the presented order type by the successor of the rank of the prepared word, hence strictly below $\rho(\theta)$. Cofinality gives the strict bound at a finite stage. Taking the supremum gives the [upper bound for $W$](../OneYTruth/WeakTR/FullUpper.lean#L8).

### Lower bound

Fix an external natural number $m$. Consider the tree of finite expansion histories starting at $\theta[m]$.

1. Each copy of $[9,14,17]$ in the initial word shares the earlier root at the second $4$. A later expansion can change the parent data needed for an earlier copy. The [sleeping-packet induction](../OneYTruth/WeakTR/PortPaidInduction.lean#L92) keeps those earlier copies together with their prefix until they become active. The [two cases of the payment argument](../OneYTruth/WeakTR/PortHeatPayment.lean#L85) cover ordinary moves and moves that raise the contour. Induction on the external number of packets supplies the [two assertions](../OneYTruth/WeakTR/PortHeatPayment.lean#L90) for each finite depth.
2. First restrict moves to the [work segment](../OneYTruth/WeakTR/PortRightWork.lean#L68). The argument [reduces to width seven](../OneYTruth/WeakTR/PortRightReduction.lean#L89), [passes to a pair](../OneYTruth/WeakTR/PortRightPairReduction.lean#L98) and [rules out a bad work history](../OneYTruth/WeakTR/PortSingleWork.lean#L85). A [rank on the well-founded part](../OneYTruth/WeakTR/PortRightWorkRank.lean#L73) strictly decreases under a legal work step.
3. To pass to unrestricted histories, split at literal ones. The [invariant](../OneYTruth/WeakTR/PortLiteralStranded.lean#L95) records a safe prefix, a bad history and the matching suffix. Choose a [bad child with the least copy count](../OneYTruth/WeakTR/MinChoice.lean#L52). When a positive step crosses the cut, the child with one fewer copy is safe by minimality. This supplies the [new safe prefix](../OneYTruth/WeakTR/PortLiteralDescent.lean#L71).
4. The lower part of the paper's ordered sum uses blocks consisting of a single $1$ followed by a run of threes. Lean [prepares the six-column configuration](../OneYTruth/WeakTR/PortLiteralSix.lean#L95) and proves that the expansion patterns for [fives](../OneYTruth/WeakTR/PortLiteralPattern.lean#L84) and [threes](../OneYTruth/WeakTR/PortLiteralPattern.lean#L111) agree on the required suffix after [two work steps](../OneYTruth/WeakTR/PortLiteralBridge.lean#L91). [Subsequent moves](../OneYTruth/WeakTR/PortLiteralFollow.lean#L92) preserve the agreement. The formal version uses nested minima for the ordered sum. First [minimize the work rank](../OneYTruth/WeakTR/PortLiteralLeast.lean#L91) at a fixed index, then [exclude a least bad index](../OneYTruth/WeakTR/PortLiteralThrees.lean#L82). The [upper part of the sum](../OneYTruth/WeakTR/PortLiteralSum.lean#L78) reduces to the same argument through the word $[1,3,4]$.
5. The resulting [absence of bad histories](../OneYTruth/WeakTR/PortLiteralComplete.lean#L71) gives [induction for the history program](../OneYTruth/WeakTR/ScriptInduction.lean#L56) with temporary true arithmetic. The [Kleene–Brouwer order](../OneYTruth/WeakTR/Program.lean#L94) has type strictly greater than $\rho(\theta[m])$. The [certificate construction](../OneYTruth/WeakTR/Guard.lean#L15) eliminates the finitely many temporary arithmetic assumptions. It can change the comparison program and preserves a lower bound on its order type. This gives the [lower bound in the source theory itself](../OneYTruth/WeakTR/Guard.lean#L98).

The external family of proofs suffices. A uniform proof inside $W$ of well-ordering at all stages would be a separate assertion. The [final combination](../OneYTruth/WeakTR.lean#L39) uses antisymmetry for $W$ and the fixed-program transfer for $W^-$.

## Paper correspondence

The lower-bound argument follows Astra and dot's *Weak20TR0_SleepingPackets_Theta10_20261214.md*, especially §7, and the block reduction in *Weak20TR0_OneY_1342581045_Strict_Lower_20261214.txt*, §4. The upper bound follows *Theta10_Multibank_Bootstrap.md* and its earlier compiler construction. The transfer between theories follows *Weak20TR0_Choice_Elimination_20261213.txt*, §6. These filenames refer to the supplied December 2026 paper notes. The Lean build uses the source files in this repository and the pinned dependencies.

## Reproduce

From the project root with the pinned toolchain, run

```sh
lake build OneYTruth.WeakTR
lake env lean OneYTruth/WeakTR.lean
```

The [verification record](README.md) includes the joint replay command and its scope.
