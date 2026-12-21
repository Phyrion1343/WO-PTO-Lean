import OneYTruth.WeakTR.PortRightSend

/-! A common interface for ordinary copies, rising copies and direct bottom payments after peeling. -/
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

structure Shipment (M : ℕ) (ι ι' : N) (K D J : Class₂ A)
    (l l' x u x' u' c a r b g e h b' g' e' h' : Obj A) : Prop where
  stock : Stock ht₀ M ι K (Trim D u) J l u'
  win : BlockMap D x u x' u'
  mv : Motion ht₀ M ι ι' a r x' u' c
  reg : RegularCut ht₀ M ι a r x'
  sm : AddressMap x u c b g e h
  lg : AddressMap x' u' c b' g' e' h'
  start : Le (slot A 7) x'
  closed : ∀ {y t v}, Filed J y t v → mem y x' → Le v x'
  mark : ∀ {i k y m}, Image g k i y → MarkAt l i m → MarkAt l' y m
  single : Single (lookup l')

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (sh : Shipment ht₀ M ι₀ ι₁ K D J l₀ l₁ x u x' u' c a r b g e h b' g' e' h')
include sh

omit s [Nonempty R] [Nonempty O] in
theorem Shipment.tile (p : Filed J y t v) (q : Image g' k y y') :
    ∃ t₁ v', Filed (Sent ht₀ M ι₀ J g') y' t₁ v' ∧
      CopyTo ht₀ M ι₀ k t t₁ ∧ CopyTo ht₀ M ι₀ k v v' := by
  obtain ⟨_,_,_,_,r,l⟩ := sh.stock.ticket p
  have z := (sh.lg.coordinates q).1
  obtain ⟨_,i⟩ := sh.mv.take (.inl (l.down sh.lg.ord r.bounds.2.1)) z
  obtain ⟨_,j⟩ := sh.mv.take l z
  exact ⟨_,_,⟨_,_,_,_,_,_,q,p,i,j,rfl⟩,i,j⟩

theorem Shipment.send (t₀ : Image g' k y y') (p : Filed J y t v) (r₀ : Receipt ht₀ M ι₀ K y t v m)
    (l : Le v u') (i : CopyTo ht₀ M ι₀ k t t₁) (j : CopyTo ht₀ M ι₀ k v v') :
    Receipt ht₀ M ι₁ K y' t₁ v' m := by
  have q := (sh.mv.render s sh.lg).2 _ _ _ (sh.lg.origin s t₀)
  have h := sh.lg.coordinates t₀
  rcases h.2.2 with rfl|n
  · obtain rfl := q.first
    obtain rfl := i.first
    obtain rfl := j.first
    exact r₀.hold sh.mv.extent.2.1 l
  exact r₀.move sh.mv sh.reg (n.up r₀.begin_ord r₀.bounds.1) l h.1 q i j (sh.mv.strict i j r₀.bounds.2.1)
#print axioms Shipment.send

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
