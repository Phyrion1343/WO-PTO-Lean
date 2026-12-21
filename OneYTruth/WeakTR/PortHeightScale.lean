import OneYTruth.WeakTR.PortHeatingLow

/-! The kth copy of the hot root has height c+k. A successor step adds exactly one. -/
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

def Plus (c k u : Obj A) := ∃ g, ScaleTest c k g u

theorem plus_low (c₀ : Shown B Γ p) (k₀ : Shown B Γ q) (u₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Plus (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (scale_test_low s (c₀.comp (m1.ground B)) (k₀.comp (m1.ground B)) h1 (u₀.comp (m1.ground B))))


theorem plus (o : IsOrd c) (q : IsOrd k) : ∃ u, Plus c k u := by
  obtain ⟨_,_,h⟩ := sum_scale s o q
  exact ⟨_,_,scale_iff.mpr h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plus.ord (p : Plus c k u) : IsOrd u := by
  obtain ⟨_,t⟩ := p
  exact t.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plus.le (p : Plus c k u) : Le c u := by
  obtain ⟨_,t⟩ := p
  exact t.2.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plus.zero_right (p : Plus c (zero A) u) : c = u := by
  obtain ⟨_,t⟩ := p
  have h := scale_iff.mp t
  exact h.start.resolve_left fun m => by
    obtain ⟨_,q⟩ := h.onto c (.inr rfl) m
    exact SetTree.zero _ _ (h.bound q).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Plus.succ (p : Plus c k u) (n : Register.Later j k) :
    ∃ v, Le c v ∧ Register.Later v u := by
  obtain ⟨g,t⟩ := p
  have h := scale_iff.mp t
  obtain ⟨v,q⟩ := h.total _ n.1
  obtain ⟨_,a,b⟩ := h.bound q
  have m : Register.Later v u := by
    refine ⟨b,?_⟩
    intro x l
    rcases SetTree.Build.compare _ _ (member_ord h.ord l) (a.ord (member_ord h.ord b))
      with m|m
    · exact .inl (a.down (member_ord h.ord b) m)
    obtain ⟨i,r⟩ := h.onto x (m.symm.imp id Eq.symm) l
    rcases n.2 _ (h.bound r).1 with y|rfl
    · exact .inl ((h.less r q).mpr y)
    exact .inr (h.single r q)
  exact ⟨v,a,m⟩

#print axioms plus
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
