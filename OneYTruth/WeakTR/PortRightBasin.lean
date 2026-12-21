import OneYTruth.WeakTR.PortRightProtect

/-! The hidden word is a string of whole direct gates and their complete bottom subtrees. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}

def InGate (S : ZeroY.Expr) (x a y : ℕ) :=
  (GateAt S y ∧ par S 0 y = some x) ∨ ∃ z, a ≤ z ∧ par S 0 y = some z

def Basin (S : ZeroY.Expr) (x a b : ℕ) :=
  x < a ∧ a ≤ b ∧ b ≤ S.values.length ∧ ∀ y, a ≤ y → y < b → InGate S x a y

theorem Basin.cover (v : Basin S x a b) (l : a ≤ y) (u : y < b) :
    ∃ z, a ≤ z ∧ GateAt S z ∧ par S 0 z = some x ∧ (z = y ∨ anc S 0 z y) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rcases v.2.2.2 y l u with ⟨g,e⟩|⟨z,t,e⟩
    · exact ⟨y,l,g,e,.inl rfl⟩
    have r : anc S 0 z y := .direct e
    obtain ⟨w,p,q,h,d⟩ := ih _ r.lt t (r.lt.trans u)
    rcases d with rfl|k
    · exact ⟨_,p,q,h,.inr r⟩
    exact ⟨_,p,q,h,.inr (k.trans r)⟩

theorem Basin.no_jump (v : Basin S x a b) (l : a ≤ y) (u : y < b)
    (p : 0 < r) (e : anc S r z y) : a ≤ z := by
  obtain ⟨_,h,g,_,d⟩ := v.cover l u
  exact h.trans (g.positive d p e)

theorem Basin.avoids (v : Basin S x a b) (g : Hot S c H p) (q : c < a)
    (l : a ≤ y) (u : y < b) : ¬g.ctx.InCone y := by
  rw [g.cone_iff]
  rintro (e|e)
  · omega
  exact q.not_ge (v.no_jump l u (g.base.symm ▸ g.pos : 0 < ht S c) e)

theorem Basin.pays (v : Basin S x a S.values.length)
    (d : Ground S) (l : a ≤ last S) (u : last S < S.values.length) :
    Inside S a ∨ Hit S 0 0 x := by
  rcases d.toShape.classify (List.length_pos_iff.mp (by omega)) with
    e|⟨k,c,h,_⟩|⟨c,H,p,h⟩|⟨c,_,_,g,h⟩
  · rcases v.2.2.2 _ l u with ⟨_,r⟩|⟨_,_,r⟩ <;> rw [e] at r <;> contradiction
  · rcases Nat.eq_zero_or_pos k with rfl|p
    · rcases v.2.2.2 _ l u with ⟨_,r⟩|⟨z,t,r⟩
      · obtain rfl := Option.some.inj (h.1.symm.trans r)
        exact .inr h
      obtain rfl := Option.some.inj (h.1.symm.trans r)
      exact .inl (.inl ⟨_,_,t,h⟩)
    exact .inl (.inl ⟨_,_,v.no_jump l u p (.direct h.1),h⟩)
  · exact .inl (.inr ⟨_,v.no_jump l u h.pos
      (.direct (h.leaf.inner H h.pos (Nat.lt_succ_self _))),h.hit⟩)
  have z := (d.toShape.lift h).anchor (by
    have e := (d.toShape.lift h).tall
    have e' := g.ht
    omega)
  rcases v.2.2.2 _ l u with ⟨t,_⟩|⟨a',t,r⟩
  · exact ((by decide : (2:ℕ) ≠ 1) (g.top.symm.trans t.tip)).elim
  obtain rfl := Option.some.inj (z.chip.bottom.symm.trans r)
  exact .inl (.inr ⟨_,t,h⟩)

#print axioms Basin.pays

end

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
