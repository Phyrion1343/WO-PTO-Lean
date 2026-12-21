import OneYTruth.WeakTR.PortLocalRows

/-! §4.2. No local point belongs to a foreign cone, even when its heat row is below the initial length. -/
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

variable {homes reds homes' reds' tickets tickets' : Obj A}

variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)

include src

theorem trace_down (h : Trace (Link f j) y x) (n : mem y d)
    (i₀ : mem (zero A) i) (l : Le i j) : Trace (Link f i) y x := by
  rcases l with m|rfl
  · refine h.induct s (S:=Trace (Link f i) y) (src.inside j) n
      (trace_link_def s (.const _ _) (.const _ _) (.const _ _)) (.refl _ _) ?_
    exact fun _ _ _ p t => t.trans (src.chains _ _ _ p _ i₀ m)
  exact h

include rows

theorem LocalRows.stays (n : mem y d) (o : Ordinary l₀ y) (k : ¬mem j b)
    (p : Trace (Link f j) y x) : mem y homes ↔ mem x homes := by
  let P v := Ordinary l₀ v ∧ (mem y homes ↔ mem v homes)
  have h : Wide P := by
    intro X Γ v r
    exact (ordinary_def s (.const _ _) r).and (Defined.arithmetic s
      (((Expr.const _ y).mem (.const _ homes)).iff (r.mem (.const _ homes))))
  have t : P x := by
    refine p.induct s (S:=P) (src.inside j) n h ⟨o,Iff.rfl⟩ ?_
    exact fun _ _ _ edge a =>
      ⟨src.targets.target edge,a.2.trans (rows.2.2 _ _ _ a.1 edge k)⟩
  exact t.2

theorem LocalRows.at_heat (n : mem y d) (q : Cone f l₀ c x y)
    (h : HeightAt f x c) : mem y homes ↔ mem x homes := by
  by_cases low : mem c b
  · constructor
    · intro ry
      obtain ⟨o,_,_,k⟩ := show HeightAt f x c from h
      have pos := Le.up (at_zero (member_ord o k.1)).symm o k.1
      have stop := (rows.2.1 _ ry).2.2.1 c ⟨pos,.inl low⟩
      exact (stop.off s src n ⟨q.2,h⟩).elim
    intro rx
    exact (SetTree.irrefl _ (h.1.1 _ ((rows.2.1 _ rx).2.1.tall src.words h) _ low)).elim
  exact rows.stays s src n q.1 low q.2

theorem LocalRows.red_end (r : mem y reds) (q : Peak f i y x)
    (h : mem b i) : mem x reds := by
  by_cases n : y = x
  · rwa [← n]
  obtain ⟨u,v,w⟩ := rows.2.1 _ (rows.1 _ r)
  obtain ⟨_,⟨_,p,a⟩,_⟩ := (q.1.first s (src.inside i) u (link_low s _ _)).resolve_left n
  obtain ⟨_,e,_,t⟩ := w.2 i h ⟨_,_,p,a⟩
  exact (e.unique s src u q) ▸ t r

#print axioms LocalRows.at_heat
#print axioms LocalRows.red_end

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
