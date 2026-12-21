import OneYTruth.WeakTR.PortRightHoldPanel

/-! Transport the history of a fixed mark at both endpoints of its interval. -/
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

def RegularCut (M : ℕ) (ι : N) (a r x : Obj A) :=
  a = zero A ∨ a = tag₁ A ∧ r = zero A ∧ ∃ i j, Stats ht₀ A M ι x i j ∧ mem (zero A) i

variable {ht₀ : ModelOf numberTruth B.test B.sets}
section
omit s [Nonempty R] [Nonempty O]
theorem Receipt.hold (v : Receipt ht₀ M ι₀ K y d e m)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (l : Le e u) : Receipt ht₀ M ι₁ K y d e m := by
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord A).1 _ (full A _) _ fr.fin.1)
  obtain ⟨i,b,a,w,rfl,rfl,rfl,h,p,r,q,t⟩ := v
  obtain ⟨h',p'⟩ := hold_panel ht₀ A _ _ _ _ _ _ _ fr.step (succ_eq fr.fin)
    ((le_num _ _ _).mp fr.bound) h p ((le_num _ _ _).mp l)
  exact ⟨i,b,a,w,rfl,rfl,rfl,h',p',r,q,t⟩

theorem Receipt.move (v : Receipt ht₀ M ι₀ K y d e m)
    (mv : Motion ht₀ M ι₀ ι₁ a r x u c) (reg : RegularCut ht₀ M ι₀ a r x)
    (l : mem x d) (q : Le e u) (t : Le k c)
    (h : CopyTo ht₀ M ι₀ k y y') (d₀ : CopyTo ht₀ M ι₀ k d d')
    (e₀ : CopyTo ht₀ M ι₀ k e e') (inc : mem d' e') :
    Receipt ht₀ M ι₁ K y' d' e' m := by
  obtain ⟨_,rfl⟩ := (numbers _ _).mp mv.old
  obtain ⟨st,tip,⟨i₀',j₀',c',rfl,rfl,rfl,pay⟩,rfl⟩ := mv
  obtain ⟨i,b,w,v₁,rfl,rfl,rfl,o,p,_,k₀',a'⟩ := v
  obtain ⟨z,_,rfl,g,rfl⟩ := h
  obtain rfl := SetTree.injective A g
  obtain ⟨_,_,f,g,rfl⟩ := d₀
  obtain rfl := SetTree.injective A f
  obtain rfl := SetTree.injective A g
  obtain ⟨_,_,f,g,rfl⟩ := e₀
  obtain rfl := SetTree.injective A f
  obtain rfl := SetTree.injective A g
  obtain ⟨d',r',p',h',e'⟩ := copy_panel ht₀ A _ _ _ _ _ _ _ _ _ _ _ st
    (succ_eq tip) pay (by
      rcases reg with r|⟨r,h,_,_,⟨_,e,rfl,_⟩,lb⟩
      · exact .inl (SetTree.injective A r)
      obtain rfl := SetTree.injective A e
      exact .inr ⟨SetTree.injective A r,SetTree.injective A h,(SetTree.lt_num A _ _).mp lb⟩)
    o p ((SetTree.lt_num _ _ _).mp l) ((le_num _ _ _).mp q) ((le_num _ _ _).mp t)
  exact ⟨i,d',_,v₁,rfl,congrArg _ h',congrArg _ e',r',p',inc,k₀',a'⟩
end
#print axioms Receipt.move

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
