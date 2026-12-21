import OneYTruth.WeakTR.PortRightWork

/-! Minimal bad continuation in the restricted tree, including the case where only deletion is legal. -/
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

def Cheapest (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (M : ℕ) (i j : N) :=
  WorkStep ht₀ A M i j ∧ Bad (Work ht₀ A M) (num A j) ∧
  ∀ p, WorkStep ht₀ A M i p →
    mem (count ht₀ A M p) (count ht₀ A M j) → ¬Bad (Work ht₀ A M) (num A p)

theorem cheapest (k : Bad (Work ht₀ A M) (num A ι₀)) : ∃ i, Cheapest ht₀ A M ι₀ i := by
  let E := Work ht₀ A M
  let P (w : Obj A) := ∃ i, E (num A ι₀) (num A i) ∧ Bad E (num A i) ∧
    ∃ j, (countNo ht₀ M).app i = j ∧ num A j = w
  have e : WRel E := work_low s ht₀ A M
  have p : Wide P := by
    intro X Γ w t
    refine Defined.exN ?_
    intro Y Δ π d i u
    refine (e (.const _ _) (Expr.num A u)).and
      ((Bad.wide s (J:=E) e (Expr.num A u)).and (Defined.exN ?_))
    intro Z Θ ρ f j g
    exact ((countNo ht₀ M).defines (f.num u) g).and
      (Defined.arithmetic s ((Expr.num A g).eq (t.comp ((d.trans f).ground B))))
  obtain ⟨y,q,r⟩ := (Bad.iff_step s (J:=E) e).mp k
  obtain ⟨b,rfl⟩ : ∃ b, y = num A b := by obtain ⟨_,_,_,l,_⟩ := q; exact ⟨_,l.symm⟩
  obtain ⟨w,_,⟨i,z,t,j,rfl,rfl⟩,v⟩ := Wide.minimal s (P:=P) p
    ⟨_,numeral_ord A ((countNo ht₀ M).app b),b,q,r,_,rfl,rfl⟩
  exact ⟨i,(work_eq ht₀ A M _ _).mp z,t,fun l u h f =>
    v _ h ⟨l,(work_eq ht₀ A M _ _).mpr u,f,_,rfl,rfl⟩⟩

omit s [Nonempty R] [Nonempty O] in
theorem Cheapest.smaller (h : Cheapest ht₀ A M ι₀ ι₁)
    (j : B.test (stepIndex M) ι₀ ι₂) (p : mem (count ht₀ A M ι₂) (count ht₀ A M ι₁)) :
    ¬Bad (Work ht₀ A M) (num A ι₂) := by
  apply h.2.2 _ ⟨j,h.1.2.1,.inr ?_⟩ p
  exact h.1.2.2.resolve_left (fun e => A.zero _ (by
    have t := (SetTree.lt_num A _ _).mp p
    rwa [e] at t))

#print axioms cheapest

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
