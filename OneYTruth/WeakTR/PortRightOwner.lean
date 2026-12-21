import OneYTruth.WeakTR.PortRightCone

/-! The upper payment of a visible carrier is made at its genuine owner. -/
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

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

omit s [Nonempty R] [Nonempty O] in
theorem Matches.owner_height (h : HeightAt f j c) : mem (tag₁ A) c := by
  obtain ⟨o,_,z,l⟩ := h
  have nj := mt₀.frm.full.domain z.choose_spec.1
  obtain ⟨_,z',p⟩ := (mt₀.frm.points _ nj).positive
  obtain rfl := z.unique mt₀.frm.words z'
  exact Le.up (first_le (member_ord o l.1) p) o l.1

theorem Matches.carrier (t : Bare d p₀ l₀ u) (p : Chip l₀ u) :
    ∃ x c, Firing d p₀ f l₀ u x c ∧ SizeAt f u c ∧ Owned f u x c := by
  obtain ⟨x,c,a,h,m,w⟩ := mt₀.frm.chip t.1.1 p
  exact ⟨_,_,⟨t,a,h,mt₀.closed_cone s h (mt₀.owner_height h)⟩,m,w⟩

omit s [Nonempty R] [Nonempty O] in
theorem Matches.tip (q : D i x) (a : SizeAt f i r) :
    ∃ h v, Register.Later r h ∧ Stats ht₀ A M ι₀ x h v ∧ TopTag l₀ i v := by
  obtain ⟨_,_,_,_,p,t,w,h,k,_⟩ := mt₀.rows q
  obtain rfl := a.unique mt₀.frm.words ⟨_,p,t⟩
  exact ⟨_,_,w,h,k⟩

omit s [Nonempty R] [Nonempty O] in
theorem Matches.normal_tip (q : D i x) (a : SizeAt f i r)
    (k : Kind l₀ i (normal A) ∨ Kind l₀ i (exitT A)) :
    ∃ h, Register.Later r h ∧ Stats ht₀ A M ι₀ x h (tag₁ A) := by
  obtain ⟨_,_,p,h,v⟩ := mt₀.tip q a
  rcases v with ⟨_,rfl⟩|⟨u,_⟩
  · exact ⟨_,p,h⟩
  rcases k with k|k
  · exact (Ordinary.off_chip mt₀.frm.data.single (.inl k) u rfl).elim
  rcases u with u|u <;> exact (tag₁₂ A (pair_split (u.unique mt₀.frm.data.single k)).1).elim

omit s [Nonempty R] [Nonempty O] in
theorem Matches.carrier_tip (q : D i x) (a : SizeAt f i r) (k : Chip l₀ i) :
    ∃ h, Register.Later r h ∧ Stats ht₀ A M ι₀ x h (slot A 2) := by
  obtain ⟨_,_,p,h,v⟩ := mt₀.tip q a
  rcases v with ⟨v,_⟩|⟨_,rfl⟩
  · rcases v with v|v
    · exact (Ordinary.off_chip mt₀.frm.data.single (.inl v) k rfl).elim
    rcases k with k|k <;> exact (tag₁₂ A (pair_split (k.unique mt₀.frm.data.single v)).1).elim
  exact ⟨_,p,h⟩

#print axioms Matches.carrier

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
