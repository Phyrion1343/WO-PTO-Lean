import OneYTruth.WeakTR.ExpandDomain

/-! Increase the available domain along the model's own natural numbers, including all nonstandard indices. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

variable {F : N → Obj A}

theorem monotone (c : Indexed F) (t : ∀ i z, mem z (F i) → mem z (F (A.raw.S i)))
    {i j : N} (l : ¬B.test lessIndex j i) {z : Obj A} (m : mem z (F i)) :
    mem z (F j) := by
  let P (k : N) := B.test lessIndex k i ∨ mem z (F k)
  have d : Defined B (one N R O) P := by
    have u : Term (one N R O).num id := .inl rfl
    have q : Defined B (one N R O) (fun k => ∃ x, F k = x ∧ mem z x) := by
      refine exObj s ?_
      intro Y Δ π r x a
      exact (graph s c (r.num u) a).and (Defined.arithmetic s ((Expr.const _ _).mem a))
    exact (Defined.test _ u (Term.const _)).or (q.congr fun k =>
      ⟨fun ⟨_,e,v⟩ => e.symm ▸ v,fun v => ⟨_,rfl,v⟩⟩)
  have b : ∀ k, P k := by
    refine numInd s A d ?_ ?_
    · by_cases e : B.test lessIndex A.raw.zero i
      · exact .inl e
      exact .inr (by rw [A.linear.trichotomous _ _ e (A.zero _)]; exact m)
    intro k v
    rcases v with u|w
    · by_cases e : B.test lessIndex (A.raw.S k) i
      · exact .inl e
      exact .inr (by rw [A.linear.trichotomous _ _ e ((A.succ _ _).mpr u)]; exact m)
    exact .inr (t _ _ w)
  exact (b j).resolve_left l

theorem joint (c : Indexed F) (t : ∀ i z, mem z (F i) → mem z (F (A.raw.S i)))
    {i j : N} (m : mem x (F i)) (n : mem y (F j)) :
    ∃ k, mem x (F k) ∧ mem y (F k) := by
  by_cases l : B.test lessIndex j i
  · exact ⟨i,m,monotone s c t (fun e => A.linear.irrefl _ (A.linear.trans _ _ _ e l)) n⟩
  exact ⟨j,monotone s c t l m,n⟩

theorem unionOf (c : Indexed F) :
    ∃ a, ∀ x, mem x a ↔ ∃ i, mem x (F i) := by
  obtain ⟨b,h⟩ := range s c
  obtain ⟨a,e⟩ := SetTree.union b
  refine ⟨a,fun x => (e x).trans ⟨?_,?_⟩⟩
  · rintro ⟨y,t,k⟩
    obtain ⟨i,rfl⟩ := (h y).mp t
    exact ⟨i,k⟩
  rintro ⟨i,t⟩
  exact ⟨_,(h _).mpr ⟨i,rfl⟩,t⟩

#print axioms joint
end Countable
end Inner

end OneY.WeakTR.Source
