import OneYTruth.WeakTR.PortWakeLetters

/-! Identify the true owner of each newly displayed carrier or exit by reading its word. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable (frm : Frame d p₀ f l₀)
include frm

theorem Frame.cargo (q : lookup f i v) (w : Whole v x) (chip : Chip l₀ i) :
    Belongs (lookup p₀) l₀ i x ∧ ∃ a, HeightAt f x a ∧ SizeAt f i a ∧ Owned f i x a := by
  obtain ⟨_,a,r,h,s₀,k⟩ := frm.chip (frm.full.domain q) chip
  have pa : mem (zero A) a := by
    obtain ⟨o,_,_,n⟩ := h
    exact Le.up (at_zero (member_ord o n.1)).symm o n.1
  obtain rfl := w.only ((Link.address frm.words q).mp ((k _ _).mpr ⟨⟨pa,.inr rfl⟩,rfl⟩))
  exact ⟨r,_,h,s₀,k⟩

omit frm in
theorem ViaT.unique (p : Single (lookup p₀)) (a : ViaT (lookup p₀) l₀ i x)
    (b : ViaT (lookup p₀) l₀ i y) : x = y := by
  obtain ⟨_,k,_,_,m,_,n,_⟩ := a
  obtain ⟨_,r,_,_,u,_,t,_⟩ := b
  obtain rfl := p k r
  obtain rfl := p m u
  exact p n t

theorem Frame.cargoT (q : lookup f i v) (w : Whole v x) (tip : Kind l₀ i (exitT A)) :
    ViaT (lookup p₀) l₀ i x ∧ SizeAt f i (tag₁ A) ∧ Owned f i x (tag₁ A) := by
  obtain ⟨_,_,_,a,_,m,k⟩ := frm.exitT (frm.full.domain q) tip
  obtain rfl := w.only ((Link.address frm.words q).mp ((k _ _).mpr
    ⟨⟨z_one A,.inr rfl⟩,rfl⟩))
  exact ⟨m,a,k⟩

omit frm in
theorem ViaT.before (o : Preorder (lookup p₀) d) (n : mem i d)
    (a : ViaT (lookup p₀) l₀ i x) : mem x i := by
  obtain ⟨_,r,g,t⟩ := a
  exact (member_ord o.ord n).1 _ (o.back n r) _
    (Belongs.before o (o.inside _ _ n r) (.inr ⟨g,t⟩))
end

#print axioms Frame.cargoT
#print axioms Frame.cargo

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
