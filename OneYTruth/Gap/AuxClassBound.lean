import OneYTruth.Gap.AuxFormClass

/-! A parameter is a varying ground object or a fixed additional
object. Splitting a bounded quantifier into these two cases gives
a formula in the expanded auxiliary language. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}


namespace Tower
open SetTree (Obj Expr)
variable {A : SetTree.Arithmetic B.test B.sets}
open scoped Classical
noncomputable section

variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {π : Y → X}
  {u v : X → U B A}

def Known (Γ : Ctx N R O X) (u : X → U B A) :=
  (∃ z, Object Γ z ∧ u = Sum.inl ∘ z) ∨ ∃ t, u = fun _ => Sum.inr t

theorem Known.const (Γ : Ctx N R O X) (x : U B A) : Known Γ (fun _ => x) := by
  cases x with
  | inl z => exact .inl ⟨_,Expr.const _ z,rfl⟩
  | inr t => exact .inr ⟨t,rfl⟩

theorem Known.comp (p : Known Γ u) (m : Map Δ Γ π) : Known Δ (u ∘ π) := by
  rcases p with ⟨z,d,rfl⟩|⟨t,rfl⟩
  · exact .inl ⟨_,d.comp (m.ground B),rfl⟩
  exact .inr ⟨t,rfl⟩

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)

omit [LinearOrder O] in
theorem constant (P : Prop) : Def B Γ (fun _ => P) := by
  have f : Def B Γ (fun _ => False) :=
    ⟨F.bot,fun _ _ => Classical.arbitrary N,fun _ _ => Classical.arbitrary R,
      fun _ _ => Classical.arbitrary O,fun _ => Term.const _,fun _ => Term.const _,
      fun _ => Term.const _,fun _ => Iff.rfl⟩
  by_cases a : P
  · exact f.neg.congr fun _ => iff_of_true not_false a
  exact f.congr fun _ => iff_of_false id a

omit [LinearOrder O] in
theorem someFin {T : Type} {s : Set T} (d : s.Finite) {Q : X → T → Prop}
    (p : ∀ t ∈ s, Def B Γ (fun x => Q x t)) :
    Def B Γ (fun x => ∃ t ∈ s, Q x t) := by
  induction s, d using Set.Finite.induction_on with
  | empty => exact (constant False).congr fun _ => by simp
  | @insert a s _ _ ih =>
    refine ((p a (by simp)).or (ih (fun t b => p t (by simp [b])))).congr fun _ => ?_
    simp

include h

theorem Known.eq (a : Known Γ u) (b : Known Γ v) :
    Def B Γ (fun x => u x = v x) := by
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨w,g,rfl⟩|⟨s,rfl⟩
  · exact (arithmetic h (d.eq g)).congr fun _ => by simp
  · exact (constant False).congr fun _ => by simp
  · exact (constant False).congr fun _ => by simp
  exact constant _

theorem Known.mem (a : Known Γ u) (b : Known Γ v) :
    Def B Γ (fun x => Tower.mem (u x) (v x)) := by
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨w,g,rfl⟩|⟨s,rfl⟩
  · exact arithmetic h (d.mem g)
  · exact (normal s).1 d
  · exact constant False
  exact constant _

theorem Known.bounded (a : Known Γ u) {Q : X → U B A → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → U B A, Known Δ z → Def B Δ (fun y => Q (π y) (z y))) :
    Def B Γ (fun x => ∃ z, Tower.mem z (u x) ∧ Q x z) := by
  have r : Def B Γ (fun x => ∃ z, Tower.mem (.inl z) (u x) ∧ Q x (.inl z)) := by
    refine exObj h ?_
    intro Y Δ π m z k
    have b : Known Δ (Sum.inl ∘ z : Y → U B A) := .inl ⟨_,k,rfl⟩
    exact (Known.mem h b (a.comp m)).and (p _ m _ b)
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩
  · exact r.congr fun _ => ⟨fun ⟨x,l,k⟩ => ⟨_,l,k⟩,by
      rintro ⟨x|x,l,k⟩
      · exact ⟨_,l,k⟩
      exact False.elim l⟩
  have w : Def B Γ (fun x => ∃ z ∈ kids (.inr t), Q x (.inr z)) := by
    apply someFin (finite _)
    intro z _
    exact p id ⟨fun a => a,fun a => a,fun a => a⟩ _ (Known.const Γ (.inr z))
  refine (r.or w).congr fun _ => ⟨?_,?_⟩
  · rintro (⟨x,l,k⟩|⟨x,l,k⟩)
    · exact ⟨.inl _,l,k⟩
    exact ⟨.inr _,l,k⟩
  rintro ⟨x|x,l,k⟩
  · exact .inl ⟨_,l,k⟩
  exact .inr ⟨_,l,k⟩

#print axioms Known.bounded
end
end Tower
end OmegaY.PTO.Gap.Aux
