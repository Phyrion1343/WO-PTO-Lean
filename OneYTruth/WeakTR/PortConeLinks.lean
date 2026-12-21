import OneYTruth.WeakTR.PortCone

/-! Chip and exit identity, and the real c-chain that defines the strict cone. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Belongs.unique (a : Single (lookup p₀)) (b : Single (lookup l₀))
    (q : Belongs (lookup p₀) l₀ i x) (r : Belongs (lookup p₀) l₀ i y) : x = y := by
  rcases q with ⟨h,k,_⟩|⟨h,_,k,_,v,_⟩ <;> rcases r with ⟨l,m,_⟩|⟨l,_,m,_,w,_⟩
  · exact a k m
  · exact (tag₀₁ A (pair_split (h.unique b l)).2).elim
  · exact (tag₀₁ A (pair_split (l.unique b h)).2).elim
  obtain rfl := a k m
  exact a v w

variable (frm : Frame d p₀ f l₀)
include frm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.chip (l : mem i d) (v : Chip l₀ i) : Packet (lookup p₀) f l₀ i := by
  rcases frm.points i l with ⟨c,_⟩|⟨c,_⟩|p|r
  · exact (Ordinary.off_chip frm.data.single (.inl c) v rfl).elim
  · exact (Ordinary.off_chip frm.data.single (.inr c) v rfl).elim
  · exact p
  rcases v with v|v <;> exact (tag₁₂ A (pair_split (v.unique frm.data.single r.1)).1).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Firing.address (q : Firing d p₀ f l₀ u x c) : Owned f u x c := by
  obtain ⟨_,_,a,b,_,m⟩ := frm.chip q.1.1.1 q.2.1.chip
  obtain rfl := a.unique frm.tree.single frm.data.single q.2.1
  obtain rfl := b.unique frm.words q.2.2.1
  exact m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Firing.payment (q : Firing d p₀ f l₀ u x c) : Link f c u x := by
  obtain ⟨o,_,_,t⟩ := q.2.2.1
  have k := Le.up (at_zero (member_ord o t.1)).symm o t.1
  exact (q.address frm _ _).mpr ⟨⟨k,.inr rfl⟩,rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.inside (j : Obj A) : Internal (Link f j) d :=
  fun _ _ l q => frm.tree.ord.1 _ l _ (frm.prior _ _ _ q).2

theorem Interior.at_base (q : Interior f l₀ c x i) (n : mem i d) :
    ∃ y, Link f c i y ∧ Trace (Link f c) y x := by
  exact (q.1.2.first s (frm.inside c) n (link_low s _ _)).resolve_left q.2

theorem Interior.height (q : Interior f l₀ c x i) (n : mem i d)
    (h : SizeAt f i b) : InPort c b := by
  obtain ⟨_,l,_⟩ := q.at_base s frm n
  obtain ⟨w,v,t⟩ := h
  obtain ⟨_,_,p⟩ := (Link.address frm.words v).mp l
  exact t.span p

omit [Nonempty R] in
theorem Cone.range (q : Cone f l₀ c x i) (n : mem i d) : Le x i :=
  q.2.le s (frm.inside c) n (member_ord frm.tree.ord n)
    (fun _ _ _ h => (frm.prior _ _ _ h).2)

#print axioms Firing.payment
#print axioms Interior.height
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
