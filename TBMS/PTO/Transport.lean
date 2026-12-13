import TBMS.PTO.Frame

namespace TBMS.PTO.Static
open YesMetaZFC.BMS Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] [WellFoundedLT X] {L : Nat → Nat → Prop}
    (W : Static L ((· < ·) : X → X → Prop)) {m : Nat}

abbrev rep (q : Fin m → Nat) (A : ValidArray) :=
  StabilityFrame.StableRepresentation (W.frame q wellFounded_lt) A

theorem copy (q : Fin m → Nat) (mono : ∀ ⦃a b⦄, a < b → L (q a) (q b))
    {A : ValidArray} (C : ExpansionContext A) (n : Nat) (f : W.rep q A) :
    ∃ g : W.rep q (A.expand n),
      g.BoundedBy (f.label ⟨C.parentColumn, by rw [C.array_length]; have := C.parentColumn_lt_lastIndex; omega⟩) := by
  let F := W.frame q wellFounded_lt
  have hrefl : F.FiniteReflectionPrinciple := W.reflection q mono wellFounded_lt
  have hlt : ∀ {a b c : X}, F.lt a b → F.lt b c → F.lt a c :=
    fun h h' => lt_trans h h'
  have htr : ∀ {j a b c}, F.stableLt j a b → F.stableLt j b c → F.stableLt j a c :=
    fun h h' => ⟨h.choose,W.trans h.choose_spec h'.choose_spec⟩
  let st := StabilityFrame.ExpansionReflectionState.iteratedState C f hrefl
    (W.finite q wellFounded_lt) hlt htr n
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

variable {Θ : Ordinal} (e : Set.Iic Θ → Nat)
    (he : ∀ ⦃a b⦄, a < b → L (e a) (e b))
    {A B : BandMatrix Θ}

abbrev labels (A : BandMatrix Θ) := W.rep (e ∘ A.endpoint) A.matrix

def transfer (mono : ∀ ⦃a b⦄, a < b → L (e a) (e b)) {source : ValidArray} {ends : Fin m → Set.Iic Θ}
    (t : EdgeTransport source ends B) (f : W.rep (e ∘ ends) source) : W.labels e B where
  label i := f.label (t.col i)
  strictlyIncreasing := fun h => f.strictlyIncreasing (t.increasing h)
  preservesAncestor := by
    intro row i k h
    obtain ⟨j,hj,a⟩ := t.edges row i k h
    obtain ⟨_,b⟩ := f.preservesAncestor a
    refine ⟨B.supported h,?_⟩
    change W.edge (e (ends j)) _ _ at b
    change W.edge (e (B.endpoint _)) _ _
    rcases hj.eq_or_lt with eq|lt
    · rw [eq]; exact b
    · exact W.weaken b (mono lt)

include he in
theorem falls (h : BandTransition B A) (f : W.labels e A) :
    ∃ g : W.labels e B, (g.label B.last < f.label A.last ∨
      g.label B.last = f.label A.last ∧ B.lastHeight < A.lastHeight) := by
  cases h with
  | trim t l => exact ⟨W.transfer e he t f,.inl (f.strictlyIncreasing l)⟩
  | refine t a b => exact ⟨W.transfer e he t f,.inr ⟨congrArg f.label a,b⟩⟩
  | copy c n t =>
    obtain ⟨g,b⟩ := W.copy _ (fun {_ _} l => he (A.increasing l)) c n f
    have hParent : c.parentColumn < A.last.val := by
      have ha := c.array_length
      have h' := c.parentColumn_lt_lastIndex
      simp only [BandMatrix.last]
      omega
    exact ⟨W.transfer e he t g,.inl (lt_trans (b _) (f.strictlyIncreasing hParent))⟩

end
end TBMS.PTO.Static
#print axioms TBMS.PTO.Static.falls

