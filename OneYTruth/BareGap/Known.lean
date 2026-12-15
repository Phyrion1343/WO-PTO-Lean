import OneYTruth.BareGap.Envelope

/-! Bounded quantification splits into a background search and finitely many additional children. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

variable {π : Y → X} {u v : X → Space C}

def Known (Γ : Set (X → U)) (u : X → Space C) :=
  (∃ z, C.Computed Γ z ∧ u = Sum.inl ∘ z) ∨ ∃ t, u = fun _ => Sum.inr t

theorem Known.const (Γ : Set (X → U)) (x : Space C) : Known Γ (fun _ => x) := by
  cases x with
  | inl z => exact .inl ⟨_,Coding.Computed.const C z,rfl⟩
  | inr t => exact .inr ⟨t,rfl⟩

theorem Known.comp (p : Known Γ u) (m : ∀ t ∈ Γ, Term Δ (t ∘ π)) : Known Δ (u ∘ π) := by
  rcases p with ⟨z,d,rfl⟩|⟨t,rfl⟩
  · exact .inl ⟨_,d.comp π m,rfl⟩
  exact .inr ⟨t,rfl⟩

theorem constant (H : HeadData V) (p : Prop) : Def V Γ (fun _ => p) := by
  have t : Def V Γ (fun _ => H.omega = H.omega) := Def.eq (Term.const _) (Term.const _)
  by_cases h : p
  · exact t.congr fun _ => iff_of_true rfl h
  exact t.neg.congr fun _ => iff_of_false (fun u => u rfl) h

theorem someFin (H : HeadData V) {T : Type} {s : Set T} (d : s.Finite) {Q : X → T → Prop}
    (p : ∀ t ∈ s, Def V Γ (fun x => Q x t)) :
    Def V Γ (fun x => ∃ t ∈ s, Q x t) := by
  induction s, d using Set.Finite.induction_on with
  | empty => exact (constant H False).congr fun _ => by simp
  | @insert a s _ _ ih =>
    refine ((p a (by simp)).or (ih (fun t b => p t (by simp [b])))).congr fun _ => ?_
    simp


theorem Known.eq (a : Known Γ u) (b : Known Γ v) :
    Def V Γ (fun x => u x = v x) := by
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨w,g,rfl⟩|⟨s,rfl⟩
  · exact (d.eq g).congr fun _ => by simp
  · exact (constant H False).congr fun _ => by simp
  · exact (constant H False).congr fun _ => by simp
  exact constant H _

theorem Known.mem (a : Known Γ u) (b : Known Γ v) :
    Def V Γ (fun x => Envelope.mem (u x) (v x)) := by
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨w,g,rfl⟩|⟨s,rfl⟩
  · exact d.mem g
  · exact apply_unary (C:=C) (Q:=s.val.base) (normal s).1 d
  · exact constant H False
  exact constant H _

theorem Known.bounded (a : Known Γ u) {Q : X → Space C → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
      ∀ z : Y → Space C, Known Δ z → Def V Δ (fun y => Q (π y) (z y))) :
    Def V Γ (fun x => ∃ z, Envelope.mem z (u x) ∧ Q x z) := by
  have r : Def V Γ (fun x => ∃ z, Envelope.mem (.inl z) (u x) ∧ Q x (.inl z)) := by
    refine Coding.Computed.ex (C:=C) (P:=fun x z => Envelope.mem (.inl z) (u x) ∧ Q x (.inl z)) ?_
    let π : X × Old V → X := Prod.fst
    have m : ∀ t ∈ Γ, Term (up Γ (fun a : Old V => a.val)) (t ∘ π) :=
      fun t l => (show Term Γ t from .inl l).fst _
    have b : Known (up Γ (fun a : Old V => a.val))
        (fun y => (Sum.inl (C.read y.2) : Space C)) := .inl ⟨_,Coding.Computed.new C Γ,rfl⟩
    exact (Known.mem b (a.comp (π:=π) m)).and (p _ m _ b)
  rcases a with ⟨z,d,rfl⟩|⟨t,rfl⟩
  · exact r.congr fun _ => ⟨fun ⟨x,l,k⟩ => ⟨_,l,k⟩,by
      rintro ⟨x|x,l,k⟩
      · exact ⟨_,l,k⟩
      exact False.elim l⟩
  have w : Def V Γ (fun x => ∃ z ∈ kids (.inr t), Q x (.inr z)) := by
    apply someFin H (finite _)
    intro z _
    exact p id (fun _ a => .inl a) _ (Known.const Γ (.inr z))
  refine (r.or w).congr fun _ => ⟨?_,?_⟩
  · rintro (⟨x,l,k⟩|⟨x,l,k⟩)
    · exact ⟨.inl _,l,k⟩
    exact ⟨.inr _,l,k⟩
  rintro ⟨x|x,l,k⟩
  · exact .inl ⟨_,l,k⟩
  exact .inr ⟨_,l,k⟩


#print axioms Known.bounded
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
