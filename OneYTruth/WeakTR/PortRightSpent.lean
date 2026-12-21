import OneYTruth.WeakTR.PortRightPeelModel

/-! Expose the genuine host payment, or decrease the tail rank by one actual inner move. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (rec₀ : Receipt ht₀ M ι₀ K x a (width ht₀ A M ι₀) m)
include rec₀

theorem Receipt.peel (book : Ledger ht₀ M t K)
    (tip : Register.Later u (width ht₀ A M ι₀)) :
    ∃ m', mem m' m ∧ StringAt ht₀ M ι₀ K x a u m' := by
  have h := rec₀.cost.2
  rcases tip.2 _ rec₀.bounds.2.1 with f|f
  · obtain ⟨n₀',rfl⟩ := (numbers _ _).mp ((omega_ord A).1 _ (full A _) _ tip.1)
    obtain ⟨i,b,v,w,rfl,rfl,d,g,r,_,k,q⟩ := rec₀
    have e := SetTree.injective A d
    rw [e] at g
    have n := succ_eq tip
    have l := (SetTree.lt_num _ _ _).mp f
    have size := (panel_bounds ht₀ A M i b).2 (by
      rw [e,n]
      by_contra d'
      have t := (A.succ n₀' _).mp d'
      have l' := (SetTree.lt_num A _ _).mpr t
      exact opposite (numeral_ord A n₀') (.inl f) (by
        rcases (SetTree.successor _ _ _).mp l' with t'|t'
        · exact t'
        exact (SetTree.irrefl _ (t' ▸ f)).elim))
    obtain ⟨p,st,z⟩ := erase_work ht₀ A M i ((SetTree.lt_num _ _ _).mpr size)
    obtain ⟨w',m',k',r',v'⟩ := follow_price s book k q st
    obtain ⟨g',p',d'⟩ := spend_zero ht₀ A _ _ _ _ _ _ _ g r e l n st.1 z
    exact ⟨m',v',.inr ⟨p,b,v,w',rfl,rfl,congrArg (num A) d',by rw [d'];exact g',p',f,k',r'⟩⟩
  exact ⟨_,h,.inl ⟨rfl,f⟩⟩

theorem Receipt.active (book : Ledger ht₀ M t K)
    (st : B.test (stepIndex M) ι₀ ι₁) (tip : Register.Later u (width ht₀ A M ι₀)) :
    (∃ m', mem m' m ∧ StringAt ht₀ M ι₁ K x a (width ht₀ A M ι₁) m') ∨
    (Motion ht₀ M ι₀ ι₁ (zero A) (zero A) x u (count ht₀ A M ι₁) ∧
      ∃ m', mem m' m ∧ StringAt ht₀ M ι₀ K x a u m') := by
  have w := rec₀
  obtain ⟨_,_,_,_,rfl,rfl,d,g,_,l,_⟩ := w
  rw [SetTree.injective A d] at g
  rcases basin_cases ht₀ A _ _ _ _ g ((SetTree.lt_num _ _ _).mp l) with e|e
  · exact .inl (rec₀.inside s book st (fun _ a => (SetTree.injective A a).symm ▸ e))
  exact .inr ⟨⟨st,tip,⟨_,_,_,rfl,rfl,rfl,e⟩,rfl⟩,rec₀.peel s book tip⟩

#print axioms Receipt.active

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
