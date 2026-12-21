import OneYTruth.WeakTR.PortBridge

/-! An arbitrary internal list of seams. The real row at the first column of each copy may use a different branch of the seam rule. -/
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

def Image (g i x y : Obj A) := lookup g (pair i x) y

def Cross (K J : Class₂ A) (g i u x v : Obj A) :=
  (∀ y, K x y → J v y) ∨
  ∃ j y z, Register.Later j i ∧ mem y u ∧ Trace K y x ∧ Image g j y z ∧ J v z

structure Copies (K J : Class₂ A) (g x u n : Obj A) : Prop where
  count : IsOrd n
  rows : Row K u
  low : WRel J
  copy : ∀ i, Le i n → Copy K J (Image g i) x u
  seam : ∀ i v, Le i n → Image g i x v → Cross K J g i u x v

variable (r₀ : Copies K J g x u a)
include r₀

theorem Copies.back (l : Le i a) (v₀ : Image g i x v) : Returns K J x v := by
  let Q (i : Obj A) := Le i a → ∀ v, Image g i x v → Returns K J x v
  have wide : Wide Q := by
    intro X Γ i h
    refine (le_def s h (.const _ a)).imp (allObj s ?_)
    intro Y Δ π m v z
    refine (Defined.arithmetic s ((Expr.const _ g).entry
      ((h.comp (m.ground B)).pair (.const _ x)) z)).imp (allObj s ?_)
    intro Z Θ ρ n j w
    exact (r₀.rows.low (.const _ x) w).imp (trace_low s r₀.low (z.comp (n.ground B)) w)
  have all : ∀ i, Q i := by
    refine Wide.induct s (P:=Q) wide ?_
    intro i ih l v e
    rcases r₀.seam _ _ l e with b|⟨j,y,z,h,m,t,p,v'⟩
    · exact high_return b
    have l' : Le j a := .inl (l.down r₀.count h.1)
    have c := r₀.copy j l'
    obtain ⟨w,q⟩ := c.full x c.pivot
    exact c.low_return s r₀.rows r₀.low m t p q v' (ih j h.1 l' w q)
  exact all i l v v₀

theorem Copies.path (l : Le i a) (m : mem y u) (q : Trace K y z)
    (c : Image g i y v) (w₀ : Image g i z w) : Trace J v w :=
  (r₀.copy i l).through_root s r₀.rows r₀.low q m c w₀ (fun _ e => r₀.back s l e)

/-- A low seam retains the lower chain to a newly copied low target.
This proof also covers an old target on the far side of the root. -/
theorem Copies.chain (l : Le i a) (m : mem y u) (q : Trace K y z)
    (c : Image g i y v) (w₀ : Image g i z w) (h : J b v) : Trace J b w :=
  (Trace.edge h).trans (r₀.path s l m q c w₀)

#print axioms Copies.back
#print axioms Copies.chain
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
