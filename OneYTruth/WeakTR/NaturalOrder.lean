import OneYTruth.WeakTR.Coding

/-! The order for an omega length class recursion is a coded well-order in the model. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {b : Bool}

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem wf_induct {D L : R}
    (h : ∀ T, (∀ i, B.mem i D → (∀ j, B.mem j D → before B L j i → ¬B.mem j T) →
      ¬B.mem i T) → ∀ i, B.mem i D → ¬B.mem i T) :
    InternalWF B D L := by
  rintro T ⟨i,u,m⟩
  by_contra z
  exact h T (fun j d h a => z ⟨j,d,a,fun k w e l => h k w l e⟩) i u m

theorem nat_order (s : Model b B) (A : Numbers B) :
    ∃ D L, InternalWO B D L ∧ (∀ i, B.mem i D) ∧
      ∀ i j, before B L i j ↔ B.test lessIndex i j := by
  have t : Defined B (one N R O) (fun i => i = i) :=
    Defined.eqN s (i:=id) (j:=id) (.inl rfl) (.inl rfl)
  obtain ⟨D,e⟩ := t.close s
  have d (i) : B.mem i D := Eq.mp (congrFun e i).symm rfl
  obtain ⟨L,l⟩ := encode s A (p:=B.test lessIndex) fun _ _ u v => Defined.test _ u v
  refine ⟨D,L,⟨?_,?_⟩,d,l⟩
  · intro i _
    refine ⟨fun h => A.linear.irrefl _ ((l _ _).mp h),fun j _ => ⟨?_,?_⟩⟩
    · rw [l,l,s.eq]
      exact or_iff_not_imp_left.mpr fun n =>
        or_iff_not_imp_left.mpr fun m => Classical.byContradiction fun t =>
          n (A.linear.trichotomous i j m t)
    intro k _ h g
    exact (l _ _).mpr (A.linear.trans _ _ _ ((l _ _).mp h) ((l _ _).mp g))
  apply wf_induct
  intro T h i _
  have a : Defined B (one N R O) (fun j => B.mem j T) :=
    Defined.mem (i:=id) (.inl rfl) (Term.const T)
  refine A.nat_induct _ (a.neg.close s) ?_ i
  intro j g
  exact h j (d j) fun k _ u => g k ((l _ _).mp u)

theorem nat_solve (s : Model b B) (A : Numbers B)
    {p : N → R → O → Prop} (d : StepRule B p) :
    ∃ E, ∀ i, ∃ H, (∀ j X, atStage B H j X ↔ B.test lessIndex j i ∧ atStage B E j X) ∧
      ∀ X, atStage B E i X ↔ p i X H := by
  obtain ⟨D,L,w,u,l⟩ := nat_order s A
  obtain ⟨E,a,_⟩ := unique_exists s w d
  refine ⟨E,fun i => ?_⟩
  obtain ⟨H,v,t⟩ := a i
  refine ⟨H,fun j X => ?_,fun X => ?_⟩
  · rw [v,l,and_iff_right (u j)]
  · rw [t,and_iff_right (u i)]

#print axioms nat_solve

end OneY.WeakTR.Source
