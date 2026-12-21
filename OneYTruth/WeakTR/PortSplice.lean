import OneYTruth.WeakTR.PortNested

/-! Equation (2). The low word is read through the predecessor of the selected seam. The right piece keeps the original address and every private boundary. -/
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

variable {h h₀ h₁ h₂ : Obj A}

def Splice (f g m e h : Obj A) :=
  ∃ u v, Restrict f (zero A) m u ∧ Restrict g m e v ∧ Join u v h

theorem splice_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l)
    (d : Shown B Γ α) (w : Shown B Γ β) :
    Defined B Γ (fun z => Splice (p z) (q z) (l z) (α z) (β z)) := by
  refine exObj s ?_
  intro Y Δ π m x t
  refine exObj s ?_
  intro Z Θ ρ n y k
  let r := (m.trans n).ground B
  let u := t.comp (n.ground B)
  exact (restrict_def s (a.comp r) (.const _ (zero A)) (c.comp r) u).and
    ((restrict_def s (b.comp r) (c.comp r) (d.comp r) k).and (join_def s u k (w.comp r)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Splice.unique (p : Splice f g m e h) (q : Splice f g m e h₀) : h = h₀ := by
  obtain ⟨u,v,x,y,z⟩ := p
  obtain ⟨_,_,x',y',z'⟩ := q
  obtain rfl := x.unique x'
  obtain rfl := y.unique y'
  exact z.unique z'

theorem splice (p : Word (zero A) d f) (q : Word (zero A) e g)
    (a : Le m d) (b : Le m e) :
    ∃ h, Word (zero A) e h ∧ Splice f g m e h := by
  have l : Le (zero A) m := (at_zero (a.ord p.finish)).symm
  obtain ⟨u,k,r⟩ := restrict s p (.inr rfl) l a
  obtain ⟨v,t,w⟩ := restrict s q l b (.inr rfl)
  obtain ⟨h,x,y⟩ := join s k t
  exact ⟨h,x,u,v,r,w,y⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Splice.read (p : Word (zero A) d f) (q : Word (zero A) e g)
    (a : Le m d) (z : Splice f g m e h) :
    AtPos h i x ↔ (InPort i m ∧ AtPos f i x) ∨ (Span m e i ∧ AtPos g i x) := by
  obtain ⟨u,v,y,r,t⟩ := z
  exact t.read.trans (or_congr (y.at_pos p (a.ord p.finish)) (r.at_pos q q.finish))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Splice.low (p : Word (zero A) d f) (q : Word (zero A) e g)
    (a : Le m d) (z : Splice f g m e h) (l : InPort i m) :
    AtPos h i x ↔ AtPos f i x :=
  (z.read p q a).trans ((or_iff_left (fun y => opposite (a.ord p.finish) l.2 y.1.1)).trans
    (and_iff_right l))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Splice.high (p : Word (zero A) d f) (q : Word (zero A) e g)
    (a : Le m d) (z : Splice f g m e h) (l : Span m e i) :
    AtPos h i x ↔ AtPos g i x :=
  (z.read p q a).trans ((or_iff_right (fun y => opposite (a.ord p.finish) y.1.2 l.1)).trans
    (and_iff_right l))

theorem Splice.ends (p : Word (zero A) d f) (q : Word (zero A) e g)
    (a : Le m d) (b : Le m e) (z : Splice f g m e h) :
    Word (zero A) e h := by
  obtain ⟨_,t,u⟩ := splice s p q a b
  exact u.unique z ▸ t

theorem Splice.first (p : Word (zero A) d f) (q : Word (zero A) e g)
    (z : Splice f g (zero A) e h) : h = g := by
  obtain ⟨u,x,y⟩ := restrict s p (.inr rfl) (.inr rfl) p.order
  have r : Join u g g := by
    rw [x.empty]
    exact fun _ => (or_iff_right (SetTree.zero _ _)).symm
  exact z.unique ⟨_,_,y,restrict_same q,r⟩

#print axioms splice
#print axioms Splice.first
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
