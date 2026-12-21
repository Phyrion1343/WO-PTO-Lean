import OneYTruth.WeakTR.PortFacing

/-! Real addresses and common segments in the two synchronized words of §3.1. -/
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

noncomputable def Addr (x : Obj A) := pair (tag₀ A) x

def Address (f i x : Obj A) := AtPos f i (Addr x)

def OffReal (L : Class₂ A) :=
  ∀ i x y, L i (pair x y) → ∀ u, x ≠ Addr u ∧ y ≠ Addr u

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.address (c : Facing L f g) (n : OffReal L)
    (p : Word d e f) (q : Word d e g) : Address f i x ↔ Address g i x := by
  constructor
  · rintro ⟨a,b,z⟩
    obtain ⟨y,h⟩ := q.find (p.span z)
    obtain ⟨u,l,v⟩ := c.read h
    have eq := p.unique l ⟨a,b,z⟩
    rcases v with rfl|v
    · exact (show AtPos g i (Addr x) from eq ▸ h)
    exact ((n _ _ _ v _).1 eq).elim
  intro h
  obtain ⟨u,l,v⟩ := c.read h
  rcases v with rfl|v
  · exact l
  exact ((n _ _ _ v _).2 rfl).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Facing.common (c : Facing L f g) (p : Word d e g)
    (z : mem (triple a b y) g) (n : ∀ i x, ¬ L i (pair x y)) :
    mem (triple a b y) f := by
  rcases c _ _ _ z with h|h
  · exact h
  obtain ⟨_,_,k⟩ := h b ⟨(p.limits z).2.1,.inr rfl⟩
  exact (n _ _ k).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Address.unique (p : Word d e f) (a₀ : Address f i x) (b₀ : Address f i y) :
    x = y := (pair_split (p.unique a₀ b₀)).2

theorem address_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (x₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Address (p τ) (q τ) (l τ)) := by
  exact (pos_def s f₀ i₀ ((Expr.const _ (tag₀ A)).pair x₀))

#print axioms Facing.address
#print axioms Facing.common
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
