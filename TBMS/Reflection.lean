import Mathlib.Data.Finset.Sort
import OneYTruth.ActualFiniteReflection
import OneYTruth.ActualTowerConstructible
import OneYTruth.InitialRepresentations
import YesMetaZFC.BMS.ExpansionReflectionInput

/-! The finite, endpoint-indexed stability frame used on a single TBMS band
partition.  Physical labels are adequate ordinals above a fixed reserve. -/

namespace TBMS

open OneYTruth.RootSemantics OneY.RootIndexed YesMetaZFC.BMS
open scoped Ordinal

universe u

/-- Indexing a finite set by its increasing enumeration avoids requiring the
two label families in a BMS reflection input to be injective or ordered. -/
private noncomputable def enumLabel (S : Finset Ordinal.{u}) (i : Nat) : Ordinal.{u} :=
  if h : i < S.card then (S.orderIsoOfFin rfl ⟨i, h⟩).val else 0

private noncomputable def labelIndex (S : Finset Ordinal.{u}) (a : S) : Fin S.card :=
  (S.orderIsoOfFin rfl).symm a

private theorem enum_labelIndex (S : Finset Ordinal.{u}) (a : S) :
    enumLabel S (labelIndex S a) = a := by
  simp [enumLabel, labelIndex]

private theorem index_lt {S : Finset Ordinal.{u}} {a b : S} (h : a < b) :
    labelIndex S a < labelIndex S b :=
  (S.orderIsoOfFin rfl).symm.strictMono h

private theorem index_le {S : Finset Ordinal.{u}} {a b : S} (h : a ≤ b) :
    labelIndex S a ≤ labelIndex S b :=
  (S.orderIsoOfFin rfl).symm.monotone h

private noncomputable def trueAtoms (n : Nat) (f : Nat → Ordinal.{u}) : List Atom := by
  classical
  let triples := (Finset.univ : Finset (Fin n × Fin n × Fin n)).toList
  exact (triples.map fun t => (⟨0, t.1, t.2.1, t.2.2⟩ : Atom)).filter
    fun e => decide (e.Valid n ∧ e.Holds R f)

private theorem trueAtoms_sound {n : Nat} {f : Nat → Ordinal.{u}} {e : Atom}
    (h : e ∈ trueAtoms n f) : e.Valid n ∧ e.Holds R f := by
  classical
  exact of_decide_eq_true (List.mem_filter.mp h).2

private theorem trueAtoms_complete {n : Nat} {f : Nat → Ordinal.{u}}
    (r a b : Fin n) (hra : r ≤ a) (hab : a < b) (hR : R 0 (f r) (f a) (f b)) :
    (⟨0, r, a, b⟩ : Atom) ∈ trueAtoms n f := by
  classical
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(r,a,b), ?_, rfl⟩, decide_eq_true ?_⟩
  · simp
  · exact ⟨⟨hra,hab,b.isLt⟩,hR⟩

private noncomputable def trueNeeds (n cut : Nat) (θ β : Ordinal.{u})
    (f : Nat → Ordinal.{u}) : List TopAtom := by
  classical
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).toList
  exact (pairs.map fun t => (⟨0, t.1, t.2⟩ : TopAtom)).filter
    fun e => decide (e.Valid n ∧ Admissible (· < ·) 0 cut θ f e ∧ e.Holds R f β)

private theorem trueNeeds_sound {n cut : Nat} {θ β : Ordinal.{u}} {f : Nat → Ordinal.{u}}
    {e : TopAtom} (h : e ∈ trueNeeds n cut θ β f) :
    e.Valid n ∧ Admissible (· < ·) 0 cut θ f e ∧ e.Holds R f β := by
  classical
  exact of_decide_eq_true (List.mem_filter.mp h).2

private theorem trueNeeds_complete {n cut : Nat} {θ β : Ordinal.{u}} {f : Nat → Ordinal.{u}}
    (r a : Fin n) (hra : r ≤ a) (hc : r.val < cut) (hθ : f r < θ) (hR : R 0 (f r) (f a) β) :
    (⟨0, r, a⟩ : TopAtom) ∈ trueNeeds n cut θ β f := by
  classical
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(r,a), ?_, rfl⟩, decide_eq_true ?_⟩
  · simp
  · exact ⟨⟨hra,a.isLt⟩,Or.inr ⟨rfl,hc,hθ⟩,hR⟩

/-- A reflection of the sorted set of physical and virtual vertices. -/
structure ReflectedLabels (S : Finset Ordinal.{u}) (cut : S) (θ β : Ordinal.{u}) where
  image : S → Ordinal.{u}
  adequate : ∀ a, Adequate (image a)
  strictMono : StrictMono image
  fixed : ∀ a < cut, image a = a.val
  bounded : ∀ a, image a < cut.val
  internal : ∀ r a b : S, R 0 r.val a.val b.val → R 0 (image r) (image a) (image b)
  top : ∀ r a : S, r < cut → r.val < θ → R 0 r.val a.val β →
    R 0 (image r) (image a) cut.val

theorem reflectLabels (S : Finset Ordinal.{u}) (cut : S) (θ β : Ordinal.{u})
    (hAdeq : ∀ a : S, Adequate a.val) (hBound : ∀ a : S, a.val < β)
    (hβ : Adequate β) (hControl : R 0 θ cut.val β) :
    Nonempty (ReflectedLabels S cut θ β) := by
  classical
  let f := enumLabel S
  let G : Diagram := ⟨S.card, trueAtoms S.card f, fun _ he => (trueAtoms_sound he).1⟩
  let c := labelIndex S cut
  let needs := trueNeeds S.card c.val θ β f
  have hId (a : S) : f (labelIndex S a) = a.val := enum_labelIndex S a
  have hF (i : Nat) (hi : i < S.card) :
      f i = (S.orderIsoOfFin rfl ⟨i,hi⟩).val := dif_pos hi
  have hRep : Representation (· < ·) Adequate R G f := by
    constructor
    · intro i hi
      rw [hF i hi]
      exact hAdeq _
    · intro i j hij hj
      rw [hF i (hij.trans hj), hF j hj]
      exact (S.orderIsoOfFin rfl).strictMono (show (⟨i, _⟩ : Fin S.card) < ⟨j, _⟩ from hij)
    · exact fun _ he => (trueAtoms_sound he).2
  obtain ⟨g, hg, hFixed, hBelow, hTop⟩ := actual_finiteReflection G c.val 0 θ β f needs
    c.isLt hRep hβ (fun i hi => (hF i hi) ▸ hBound _) ((hId cut).symm ▸ hControl)
    (fun _ he => (trueNeeds_sound he).1) (fun _ he => (trueNeeds_sound he).2.1)
    (fun _ he => (trueNeeds_sound he).2.2)
  refine ⟨⟨fun a => g (labelIndex S a), fun a => hg.domain _ (labelIndex S a).isLt,
    fun a b hab => hg.ordered _ _ (index_lt hab) (labelIndex S b).isLt,
    fun a ha => (hFixed _ (index_lt ha)).trans (hId a),
    fun a => (hBelow _ (labelIndex S a).isLt).trans_eq (hId cut), ?_, ?_⟩⟩
  · intro r a b hr
    have h := trueAtoms_complete (f := f) (labelIndex S r) (labelIndex S a) (labelIndex S b)
      (index_le hr.index_le) (index_lt hr.strict) (by simpa only [hId] using hr)
    exact hg.relations _ h
  · intro r a hc hθ hr
    have h := trueNeeds_complete (f := f) (labelIndex S r) (labelIndex S a)
      (index_le hr.index_le) (index_lt hc) (by simpa only [hId] using hθ)
      (by simpa only [hId] using hr)
    change R 0 _ _ _
    rw [← hId cut]
    exact hTop _ h

/-- The fixed sentinel bounds the roots of present and future band partitions. -/
abbrev BandLabel (s : Ordinal.{u}) :=
  {a : Ordinal.{u} // s < a ∧ a < ω₁ ∧ Adequate a}

def bandFrame {m : Nat} (roots : Fin m → Ordinal.{u}) (s : Ordinal.{u}) :
    StabilityFrame (BandLabel s) where
  lt a b := a.val < b.val
  stableLt j a b := ∃ hj : j < m, R 0 (roots ⟨j, hj⟩) a.val b.val
  lt_wellFounded := InvImage.wf Subtype.val Ordinal.lt_wf
  stableLt_lt := fun ⟨_,h⟩ => h.strict

theorem bandFrame_finite {m : Nat} (roots : Fin m → Ordinal.{u}) (s : Ordinal.{u}) :
    (bandFrame roots s).FiniteLevelSupport :=
  fun _ _ => ⟨m, fun _ h => h.choose⟩

theorem bandFrame_trans {m : Nat} {roots : Fin m → Ordinal.{u}} {s : Ordinal.{u}}
    {j : Nat} {a b c : BandLabel s} (hab : (bandFrame roots s).stableLt j a b)
    (hbc : (bandFrame roots s).stableLt j b c) : (bandFrame roots s).stableLt j a c :=
  ⟨hab.choose, hab.choose_spec.trans hbc.choose_spec⟩


/-- Every finite band partition has the actual reflection principle required
by the BMS copying theorem. All row roots, including repeated uses of a root,
are fixed by reflection of the finite set below the physical cut. -/
theorem bandFrame_reflection {m : Nat} (roots : Fin m → Ordinal.{u}) (s : Ordinal.{u})
    (hs : Adequate s) (hRoots : ∀ j, Adequate (roots j))
    (hReserve : ∀ j, roots j ≤ s) (hMono : StrictMono roots) :
    StabilityFrame.FiniteReflectionPrinciple (bandFrame roots s) := by
  classical
  intro l u d
  let a := d.lowerBound.val
  let b := d.upperBound.val
  let low (i : Fin l) := (d.lower i).val
  let up (i : Fin u) := (d.upper i).val
  let S : Finset Ordinal := {s, a} ∪ Finset.univ.image roots ∪
    Finset.univ.image low ∪ Finset.univ.image up
  have mem (x : Ordinal) : x ∈ S ↔
      x = s ∨ x = a ∨ (∃ j, roots j = x) ∨ (∃ i, low i = x) ∨ ∃ i, up i = x := by
    simp [S]
  let reserve : S := ⟨s, (mem _).mpr (Or.inl rfl)⟩
  let cut : S := ⟨a, (mem _).mpr (Or.inr (Or.inl rfl))⟩
  let root (j : Fin m) : S := ⟨roots j, (mem _).mpr (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)))⟩
  let X (i : Fin l) : S := ⟨low i, (mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))))⟩
  let Y (i : Fin u) : S := ⟨up i, (mem _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩))))⟩
  obtain ⟨hk,hRel⟩ := d.lowerBound_stableLt_upperBound
  have hsa : s < a := d.lowerBound.property.1
  have hab : a < b := hRel.strict
  have hLo (i : Fin l) : X i < cut := d.lower_lt_lowerBound i
  have hUp (i : Fin u) : cut ≤ Y i := by
    rcases d.lowerBound_le_upper i with h | h
    · exact le_of_lt h
    · change d.lowerBound.val ≤ (d.upper i).val
      exact (congrArg (fun x : BandLabel s => x.val) h).le
  have hRestrict (x : S) : Adequate x.val ∧ x.val < b := by
    obtain ⟨x,hx⟩ := x
    rcases (mem x).mp hx with rfl | rfl | ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨hs,hsa.trans hab⟩
    · exact ⟨d.lowerBound.property.2.2,hab⟩
    · exact ⟨hRoots j,(hReserve j).trans_lt (hsa.trans hab)⟩
    · exact ⟨(d.lower i).property.2.2,lt_trans (hLo i) hab⟩
    · exact ⟨(d.upper i).property.2.2,d.upper_lt_upperBound i⟩
  obtain ⟨g⟩ := reflectLabels S cut (roots ⟨d.level,hk⟩) b
    (fun x => (hRestrict x).1) (fun x => (hRestrict x).2) d.upperBound.property.2.2 hRel
  have fixR (j : Fin m) : g.image (root j) = roots j :=
    g.fixed _ ((hReserve j).trans_lt hsa)
  have fixX (i : Fin l) : g.image (X i) = low i := g.fixed _ (hLo i)
  have above (i : Fin u) : s < g.image (Y i) := by
    exact (g.fixed reserve hsa).symm.trans_lt
      (g.strictMono ((d.upper i).property.1 : reserve < Y i))
  let im (i : Fin u) : BandLabel s := ⟨g.image (Y i),above i,
    (g.bounded _).trans d.lowerBound.property.2.1,g.adequate _⟩
  refine ⟨⟨im, ?_, fun i => g.bounded _, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    change low i < g.image (Y j)
    rw [← fixX]
    exact g.strictMono ((hLo i).trans_le (hUp j))
  · intro i j level h
    obtain ⟨hj,hr⟩ := h
    refine ⟨hj,?_⟩
    simpa only [fixX,fixR] using g.internal (root ⟨level,hj⟩) (X i) (Y j) hr
  · intro i j h
    exact g.strictMono (show Y i < Y j from h)
  · intro i j level h
    obtain ⟨hj,hr⟩ := h
    refine ⟨hj,?_⟩
    simpa only [fixR] using g.internal (root ⟨level,hj⟩) (Y i) (Y j) hr
  · intro i level hj h
    obtain ⟨hl,hr⟩ := h
    let j : Fin m := ⟨level,hl⟩
    refine ⟨hl,?_⟩
    simpa only [fixR] using g.top (root j) (Y i) ((hReserve j).trans_lt hsa)
      (hMono (show j < ⟨d.level,hk⟩ from hj)) hr

/-- All new labels lie below the *old bad-root label* in the same band frame.
The additional reflected block used in the BMS proof is restricted away. -/
theorem bandCopy_below_badRoot {m : Nat} (roots : Fin m → Ordinal.{u}) (s : Ordinal.{u})
    (hs : Adequate s) (hRoots : ∀ j, Adequate (roots j))
    (hReserve : ∀ j, roots j ≤ s) (hMono : StrictMono roots)
    {A : ValidArray} (C : ExpansionContext A) (n : Nat)
    (f : StabilityFrame.StableRepresentation (bandFrame roots s) A) :
    ∃ g : StabilityFrame.StableRepresentation (bandFrame roots s) (A.expand n),
      g.BoundedBy (f.label ⟨C.parentColumn, by rw [C.array_length]; have := C.parentColumn_lt_lastIndex; omega⟩) := by
  let frame := bandFrame roots s
  have hrefl : frame.FiniteReflectionPrinciple :=
    bandFrame_reflection roots s hs hRoots hReserve hMono
  have hlt : ∀ {a b c : BandLabel s}, frame.lt a b → frame.lt b c → frame.lt a c :=
    fun h h' => lt_trans h h'
  have htr : ∀ {j a b c}, frame.stableLt j a b → frame.stableLt j b c → frame.stableLt j a c :=
    fun h h' => bandFrame_trans h h'
  let st := StabilityFrame.ExpansionReflectionState.iteratedState C f hrefl
    (bandFrame_finite roots s) hlt htr n
  let w := st.reflectionWitness hrefl
  refine ⟨st.boundedExpansionRepresentation w hlt htr,?_⟩
  have hb := st.boundedExpansionRepresentation_boundedBy w hlt htr
  have hEq := st.lastCopy_eq (⟨0,C.blockLength_pos⟩ : Fin C.blockLength)
  have hp : C.parentColumn < A.raw.length := by
    rw [C.array_length]
    exact C.parentColumn_lt_lastIndex.trans (Nat.lt_succ_self _)
  have hRoot : st.reflectionInput.lowerBound = f.label ⟨C.parentColumn, hp⟩ := by
    change st.current.label st.lowerBoundColumn = _
    simpa [StabilityFrame.ExpansionReflectionState.lowerBoundColumn] using hEq
  simpa only [hRoot] using hb


open OneYTruth.InitialStage

/-- Uniform row roots for all partitions below a countable height, including
its last endpoint.  Countability is needed at the supremum of predecessors. -/
theorem exists_rowEndpoints (Θ : Ordinal.{u}) (hΘ : Θ < ω₁) :
    ∃ e : Set.Iic Θ → Index.{u}, StrictMono e ∧
      ∀ i, (e i).val ∈ initialClub ∧ Adequate (e i).val := by
  let γ := Order.succ Θ
  have hγ : γ < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt hΘ
  haveI : Countable γ.ToType := by
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_toType]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hγ)
  let prev (i : γ.ToType) (p : ∀ j < i, Index.{u}) : Index.{u} :=
    ⟨⨆ j : Set.Iio i, (p j.val j.property).val,
      Ordinal.iSup_lt_omega_one (fun j => (p j.val j.property).property)⟩
  let step (i : γ.ToType) (p : ∀ j < i, Index.{u}) := nextEndpoint (prev i p)
  let E : γ.ToType → Index.{u} := wellFounded_lt.fix step
  have eqn (i : γ.ToType) : E i = nextEndpoint (prev i (fun j _ => E j)) :=
    WellFounded.fix_eq wellFounded_lt step i
  have inc : StrictMono E := by
    intro i j hij
    change (E i).val < (E j).val
    calc
      _ ≤ (prev j (fun k _ => E k)).val :=
        Ordinal.le_iSup (fun k : Set.Iio j => (E k.val).val) ⟨i,hij⟩
      _ < (nextEndpoint (prev j (fun k _ => E k))).val := lt_nextEndpoint _
      _ = _ := congrArg Subtype.val (eqn j).symm
  let ix (i : Set.Iic Θ) : γ.ToType :=
    Ordinal.ToType.mk ⟨i.val,show i.val < Order.succ Θ from
      (show i.val ≤ Θ from i.property).trans_lt (Order.lt_succ Θ)⟩
  have hix : StrictMono ix := fun _ _ h => Ordinal.ToType.mk.strictMono h
  refine ⟨fun i => E (ix i), inc.comp hix, ?_⟩
  intro i
  change (E (ix i)).val ∈ initialClub ∧ Adequate (E (ix i)).val
  rw [eqn (ix i)]
  exact ⟨nextEndpoint_mem _,initialClub_adequate ambientTruth_mem_L
    (nextEndpoint_mem _) (omega_lt_nextEndpoint _)⟩

/-- Seed labels for any finite BMS quotient supported on these bands, uniformly
above the reserve selected for the full row-height interval. -/
theorem bandInitialRepresentation {m : Nat} (roots : Fin m → Ordinal.{u})
    (s : Index.{u}) (hReserve : ∀ j, roots j ≤ s.val)
    (A : ValidArray) (hBands : ∀ {j i k : Nat}, isAncestor A.raw j i k = true → j < m) :
    Nonempty (StabilityFrame.StableRepresentation (bandFrame roots s.val) A) := by
  have hAbove (n : Nat) : s.val < (endpointChain s n).val :=
    (lt_nextEndpoint s).trans_le ((endpointChain_strictMono s).monotone (Nat.zero_le n))
  let f (i : Fin A.raw.length) : BandLabel s.val :=
    ⟨(endpointChain s i.val).val,hAbove _,(endpointChain s i.val).property,
      initialClub_adequate ambientTruth_mem_L (endpointChain_mem _ _) (omega_lt_endpointChain _ _)⟩
  refine ⟨⟨f,fun h => endpointChain_strictMono s h,?_⟩⟩
  intro j i k h
  let q : Fin m := ⟨j,hBands h⟩
  exact ⟨q.isLt,initialClub_relation (endpointChain_mem _ _) (endpointChain_mem _ _)
    (endpointChain_strictMono s (isAncestor_lt h)) ((hReserve q).trans (hAbove i.val).le) 0⟩


/-- Transfer a representation through a refinement or a canonical coarsening.
For each target ancestor edge one source band must carry that edge with an
upper endpoint at least as large. No predecessor of a limit endpoint is used. -/
def transportBandRepresentation {m n : Nat} {old : Fin m → Ordinal.{u}}
    {new : Fin n → Ordinal.{u}} {s : Ordinal.{u}} {A B : ValidArray}
    (f : StabilityFrame.StableRepresentation (bandFrame old s) A)
    (col : Fin B.raw.length → Fin A.raw.length) (hcol : StrictMono col)
    (hEdges : ∀ (row : Nat) (i k : Fin B.raw.length),
      isAncestor B.raw row i.val k.val = true →
      ∃ (h : row < n) (q : Fin m), new ⟨row,h⟩ ≤ old q ∧
        isAncestor A.raw q.val (col i).val (col k).val = true) :
    StabilityFrame.StableRepresentation (bandFrame new s) B where
  label i := f.label (col i)
  strictlyIncreasing h := f.strictlyIncreasing (hcol h)
  preservesAncestor {row i k} h := by
    obtain ⟨hj,q,hRoot,hA⟩ := hEdges row i k h
    obtain ⟨_,hr⟩ := f.preservesAncestor (left := col i) (right := col k) hA
    exact ⟨hj,hr.weaken hRoot⟩

end TBMS

