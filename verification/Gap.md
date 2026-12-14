# WO ordinals of the finite thin Gap theories

[Original.positive_sup](../OneYTruth/Gap/Conventions.lean#L65) proves

$$
\sup_{k\ge 1}|G_k|_{\mathrm{WO}}=\operatorname{otp}(\omega\text{-Y}).
$$

The supremum ranges over **individual** WO ordinals for positive external
dimensions. The order on the right is the lexicographic order of the
standard generated expressions in the exact-integer, weak-magma version
without extraction. See [Native.lean](../OneYTruth/OmegaPTO/Native.lean#L10).
The comparison has no additional mathematical hypotheses. The
[combined theorem](../OrdinalPTO.lean#L45) also gives the strict lower
bound in dimension one and the upper bounds in all positive dimensions.

| Lean result in `OmegaY.PTO.Gap.Original` | Meaning |
| --- | --- |
| [sup_eq_omega](../OneYTruth/Gap/Exact.lean#L58) | The same equality in the internal indexing convention, where `pto i` denotes the WO ordinal of Gᵢ₊₁ |
| [dimension_bounds](../OneYTruth/Gap/Conventions.lean#L73) | For each k ≥ 1, the WO ordinal of Gₖ is at most `b (k+2)`, the rank of the seed (1,k+4), and strictly below ω-Y |
| [omega_le_sup](../OneYTruth/Gap/Lower.lean#L37) | Cofinality of the lower witnesses with a shift of dimension |
| [G1_lt_omega](../OneYTruth/Gap/Conventions.lean#L82) | The WO ordinal of G₁ is strictly below ω-Y |
| [one_y_le_G3](../OneYTruth/Gap/Conventions.lean#L79) | The rank of (1,4), equal to the generated 1-Y order type, is at most the WO ordinal of G₃ |
| [one_y_lt_G1](../OneYTruth/Gap/GOne.lean#L38) | The order type of the generated 1-Y expressions is strictly below the WO ordinal of G₁ |
| [G1_interval](../OneYTruth/Gap/GOne.lean#L41) | The WO ordinal of G₁ lies strictly between 1-Y and ω-Y |
| [seed_lt_G1](../OneYTruth/Gap/GOne.lean#L46) | The same strict lower estimate in terms of the rank of (1,4) |

## Strict lower bound in dimension one

The [strict witness](../OneYTruth/Gap/GOne.lean#L22) is a total Boolean
program on all natural numbers with no unbounded search. The original
one-dimensional theory proves its WO sentence. Its actual order type
strictly exceeds the lexicographic type of the standard generated 1-Y
expressions. By [rank_calibration](../OneYTruth/OmegaPTO.lean#L40), this gives
the strict bound for the rank of the seed (1,4) from Theorem 1.1 of the
Gap manuscript. We retain outer exhaustion. This separate argument
does not settle whether the theory proves WO for the specific transcript
program in the manuscript.

1. [GOneGridAxis](../OneYTruth/Gap/GOneGridAxis.lean) places the low
   endpoints in a single grid row. At endpoint b below the head height,
   and internal band j, the first coordinate of a triangular rank is
   ωb + j. A root below b supplies the second coordinate, with b reserved
   for the top marker. The top endpoint uses the subsequent rows indexed
   by the bands. [GOneGrid](../OneYTruth/Gap/GOneGrid.lean) obtains
   enough space after all parameters for each internal bound.
2. [GOneBuild](../OneYTruth/Gap/GOneBuild.lean) checks partial histories
   on this grid. [GOneFirst](../OneYTruth/Gap/GOneFirst.lean) uses
   internal induction on the same grid to locate a first disagreement.
   [GOneCuts](../OneYTruth/Gap/GOneCuts.lean) gives the initial edges.
3. [GOneReadReflect](../OneYTruth/Gap/GOneReadReflect.lean) prefixes each
   diagram with every allowed band number and the ordinal ω. Reflection
   fixes these positions. Removing the prefix recovers a pair table.
   [G1_pairs](../OneYTruth/Gap/GOne.lean#L17) gives a single derivation
   quantifying over the entire internal number sort.
4. [GOneCalc](../OneYTruth/Gap/GOneCalc.lean) transfers the uniform
   numerical stage plan with the band bound as a parameter. In the
   auxiliary arithmetic theory this supplies induction on every block,
   including those with nonstandard indices in Henkin models.
5. [GOneSum](../OneYTruth/Gap/GOneSum.lean) orders the pair presentations
   by block number and adds a greatest point. Its rank dominates each
   block type and hence [their supremum](../OneYTruth/PairPTO/Calibration.lean#L114),
   the generated 1-Y order type. The order type of the entire sum with
   its greatest point is strictly larger than the rank of that point.
   [GOneSumTransfer](../OneYTruth/Gap/GOneSumTransfer.lean) proves
   induction for this sum and eliminates true arithmetic via
   `strong_cofinal`. Elimination can change the program and preserves
   the lower bound on its order type. [GOneTransfer](../OneYTruth/Gap/GOneTransfer.lean)
   carries that program into the original first-order theory.

## Theory and WO convention

[Original.lean](../OneYTruth/Gap/Original.lean#L16) takes the supremum of
actual order types having a derivation in `Readback.thin ∅` from
`Thin.theory true i`. The underlying finitary calculus uses universally
closed hypotheses. The arithmetic definitions are eliminated. See
[Eliminate.derives](../OneYTruth/Gap/Eliminate.lean#L168) and
[Original.valid_wo](../OneYTruth/Gap/Original.lean#L43).

- [Outer.lean](../OneYTruth/Gap/Outer.lean#L223) gives the outer axioms
  and relativizes the full Separation and Replacement schemes to the head.
  [Theory.lean](../OneYTruth/Gap/Theory.lean#L44) adds Choice, HC and V=L
  in the head, outer NoEnum, the supply sentence, and exhaustion.
- [Layout.lean](../OneYTruth/Gap/Layout.lean#L39) uses the grid length
  (a+1)ᵏ(N+1), cutoff aᵏ(4N+40), and clocks a+ω+ωI and a+ω+ωI+ω.
  The grid uses a itself as the top coordinate. Its internal old codes
  use a separate marker. Each internal N has a certificate. The intended
  outer height is aᵏ·ω.
- [DomainCode.lean](../OneYTruth/Gap/DomainCode.lean#L15) requires a recursive
  numerical domain, an externally decidable restricted relation, and an
  actual well-order. The WO formula states strict linearity on the domain
  and absence of a set-coded descending sequence. The broad definition
  reads a positive test as output 1. It does not require that particular
  index to halt on negative inputs.
- [total_sup and primitive_sup](../OneYTruth/Gap/Conventions.lean#L55)
  prove the same supremum for Boolean decision procedures on all of ℕ
  and for procedures with no unbounded search.
  [primitive_witness](../OneYTruth/Gap/Conventions.lean#L14) retains the
  actual program index in the transferred WO proof. The coincidence here
  concerns suprema over dimensions.

## Earlier comparisons and auxiliary results

[Single.lean](../OneYTruth/Gap/Single.lean) proves an unconditional cofinality
result. Let A(k,r) be ACA₀ extended by the single sentence `Sentence.scheme k r`
with r+1 bands. For each positive k the supremum over r of the WO ordinals
of A(k,r) is `b (k+1)`. Taking the supremum over positive k gives `omegaType`.
The proof also works under the convention that requires derivable Boolean
totality and strict linearity. It uses actual presentations on all of ℕ.
It allows the program code to change during elimination of arithmetic truth.

[BandJump.lean](../OneYTruth/Gap/BandJump.lean) additionally separates any
finite prefix from the next single sentence in each positive dimension.
The ordinary WO ordinal of the prefix is strictly smaller than the strong
WO ordinal of the next singleton. This establishes an ordinal comparison.
Derivability of the earlier axioms from the later one is not used.

[Single.comparison](../OneYTruth/Gap/Single.lean#L157) gives a conditional route
to the intended target. It has two independent inputs.

1. For each k and r, some Gᵢ interprets A(k,r). In particular the translation
   preserves the WO conclusion for the same primitive recursive program.
   The index i can depend on both k and r.
2. Every WO proof in Gᵢ gives a `Heap.State.Program` in some finite dimension.
   Both dimension and band count may depend on the individual proof.

The pointwise route in [Stages.lean](../OneYTruth/Gap/Stages.lean) is stronger.
It uses fixed-dimensional calibration and comparisons of adjacent WO spectra.
The unary seed is identified by the previous 1-Y result. Higher finite
notation identifications are hypotheses of `with_notations`.

| Files | Verified scope |
| --- | --- |
| Single, BandJump, Stages, Supremum | Single-sentence cofinality, strict growth, transfer of derivations, conditional pointwise and supremum results |
| Saturation, Anchors, FairBridge | Strong tables, static prices with a separator, bounds on executions |
| NameTransport, Bounding, Unpack | Typed renaming, witness cuts, shared prefixes and register opening |
| Allocation, Dynamic, Prices | Allocation after reflection, re-entry below a smaller block, prices for arguments and continuations |
| Continuations | Bidirectional conversions of priced recursive bodies relative to semantic data for atomic values |
| Heap, Reindex, Merge, Append | Stored environments, capture and address checks, merging overlapping stores, installing new records |
| Resume | Returning a bounded witness and funding the next allocation from the original reserve |
| Tickets, Challenge, Execution | Issuing actual tickets, answer histories, local instruction invariants and the resulting order bound |
| LexProgram | Concrete programs for strict descent under a finite lexicographic tuple of natural numbers |
| Rank, Uniform, Refine | Rank induction instances, pullback along uniform addresses, schedules for layered recursion |
| Clock, History, Placement, Tarski, Certificates | Clock bounds, conditional coverage, semantic truth tables, row checks and budgets |
| Blocks, Markers, Schemes | Finite blocks, padded keys, finite fragments and WO spectra |
| Reduct, Arithmetic, Descent, Transfer, Readback | Guarded arithmetic translation, coded descent and induction in Henkin models, transfer for the same program, readback along a compatible tower |
| Outer, Graph, Head, NoEnum, Delta, Names, Closure | Set axioms, coded functions, head schemes, non-enumeration, bounded absoluteness and sufficient conditions for a term model |
| Numerals, Index, GridIso, GridFormula, Layout, Levels, Theory | Grid, ordinal arithmetic, clock, constructible histories and the certificate for every internal natural number |
| Parse, Pure, Val, Truth, Thin | Syntax trees, valuations, Tarski clauses, definable subsets and the model characterization of the fixed sentences |
| Hull, HullRead, InternalHull, Chart, Canonical | Hull arguments for standard and internal tuples, first differences, missing points and ordinal coordinates |
| Image, Enumeration, Recode | Internal bijections, construction of the order real from projection graphs, conditional comparison with adjacent dimensions |
| OldInduction, NatPlus, PairGraph, HeadTest, Mixed | Zero and successor in the head, arithmetic recursion certificates, pairing and the equivalence of mixed induction and projection graphs |
| KeyDecode, EdgeCode, Rows | Finite coordinate orders, decoding of markers, construction of the edge real from a bounded query, assembly of the two codes |

## Unconditional lower bound

[Lower.lean](../OneYTruth/Gap/Lower.lean) proves `Original.omega_le_sup`
without any mathematical hypotheses. The spectrum is that of
[Original.proves](../OneYTruth/Gap/Original.lean) for declared domains.
`pto i` refers to G at positive external dimension i+1. For a price
arity k, `Original.lower_witness` obtains a proof in dimension k+2.
Two extra coordinates hold the endpoint and band. This shift is harmless
for the supremum and does not establish a strict lower bound at fixed k.

- PacketNatural, PacketGrid and PacketTail prove that finitely many
  parameters fit before the last row of a new packet. This uses
  exhaustiveness and includes nonstandard internal lengths.
- RowGrid places each request in that row. RowRecRows constructs the
  table with both positive and negative queries.
- HullListings obtains the internal enumerations from constructibility.
  HullSupply and SegmentBound turn the resulting chains into a proof.
- Eliminate and DomainCode return the conclusion to the original
  language, including declared domains.

## Unconditional upper bound

[Exact.lean](../OneYTruth/Gap/Exact.lean#L22) combines the two parts
of the upper proof for each fixed external dimension.

1. [CompCompiler.lean](../OneYTruth/Gap/CompCompiler.lean) translates a
   refutation in the auxiliary calculus into an execution on a finite
   number of bands. [AuxTransfer.lean](../OneYTruth/Gap/AuxTransfer.lean)
   relates the execution bound to the original WO spectrum.
2. [SetTreeInterpret.lean](../OneYTruth/Gap/SetTreeInterpret.lean) selects
   one script before considering the arithmetic model. If every constructible
   ordinal is countable in L, [ScriptSolution.lean](../OneYTruth/Gap/ScriptSolution.lean)
   pulls the joint recursion back along the rank clock.
   [ScriptReads.lean](../OneYTruth/Gap/ScriptReads.lean) gives a bounded
   formula for reading the resulting class. In the other case
   [SetTreeSolution.lean](../OneYTruth/Gap/SetTreeSolution.lean)
   constructs a set history inside L.
3. [NameSchedule.lean](../OneYTruth/Gap/NameSchedule.lean) assigns disjoint
   rows to satisfaction by internal depth, candidate members, and equality
   by mutual matching. [ScheduleFormula.lean](../OneYTruth/Gap/ScheduleFormula.lean)
   proves uniform first-order definability. [NameScheduledEval.lean](../OneYTruth/Gap/NameScheduledEval.lean)
   verifies that only earlier records are read for the semantic clauses.
4. [SetTreeNames.lean](../OneYTruth/Gap/SetTreeNames.lean) builds the
   extensional quotient. The early names recover the old carrier.
   [NameLateGeneration.lean](../OneYTruth/Gap/NameLateGeneration.lean)
   handles both directions of the valuation correspondence, including
   internally finite lists of nonstandard length. [LatePresent.lean](../OneYTruth/Gap/LatePresent.lean)
   supplies the original theory model with the placement needed for WO
   transfer.

## Verification

Run the following in the project root with the pinned toolchain and
dependencies. The aggregate entry imports every Gap source module.

```sh
lake build OneYTruth.Gap
lake env lean -DautoImplicit=false OneYTruth/Gap.lean
lake env lean --run Replay.lean $(cat verification/GapModules.txt)
lake env lean --run Replay.lean --local OneYTruth.Gap
```

The 2026-12-14 run used Lean 4.33.1. The local base revision was
`b13ce446d7a25b6e7fe380502cfd370020b020e1`. Compilation was incremental
with prebuilt copies of the pinned dependencies. A fresh checkout build
has not been tested. See the [combined verification record](README.md)
for the replay of the full project including this entry.

| Check | Result |
| --- | --- |
| [Entry axiom reports](GapAxioms.txt) | 293 reports, each using a subset of `propext`, `Classical.choice` and `Quot.sound` |
| [Gap replay](GapReplay.txt) with [explicit module list](GapModules.txt) | 498 modules, 16,134 unique declarations, 16,071 replayed, 63 generated `_unsafe_rec` helpers excluded |
| [Transitive project replay](GapLocalReplay.txt) | 1,819 modules, 43,058 unique declarations, 42,897 replayed, 161 unsafe or partial declarations excluded |

[Replay.lean](../Replay.lean) rejects local axioms and direct uses of
`sorryAx`. It replays safe total declarations and checks their types.
The transitive run includes the local source namespaces selected by
`--local` and imports external dependencies separately. The two replay
counts overlap.
