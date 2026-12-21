import OneYTruth.WeakTR.DiagramRequest

/-! Definability of the ordinal-valued assignment, frozen labels, and order constraints. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

omit [Nonempty N] [Nonempty R] in
theorem label_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) (d : Shown B Γ v₁) :
    Defined B Γ (fun u => Label (p u) (q u) (l u) (v₁ u)) :=
  ((Defined.arithmetic s (d.mem b)).or (Defined.arithmetic s (d.eq b))).and (Defined.arithmetic s (a.entry c d))

theorem total_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun u => Total (p u) (q u) (l u)) := by
  refine allObj s ?_
  intro Y Δ π m x i
  refine (Defined.arithmetic s (i.mem (a.comp (m.ground B)))).imp (exObj s ?_)
  intro Z Θ ρ n y j
  let e := (m.trans n).ground B
  let f := i.comp (n.ground B)
  refine (label_def s (b.comp e) (c.comp e) f j).and (allObj s ?_)
  intro T Ξ σ t z k
  let g := t.ground B
  exact (label_def s ((b.comp e).comp g) ((c.comp e).comp g) (f.comp g) k).imp
    (Defined.arithmetic s (k.eq (j.comp g)))

theorem pins_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun u => Pins (p u) (q u) (l u)) := by
  refine allObj s ?_
  intro Y Δ π m x i
  refine allObj s ?_
  intro Z Θ ρ n y j
  let r := (m.trans n).ground B
  let v := i.comp (n.ground B)
  exact (Defined.arithmetic s ((a.comp r).entry v j)).imp
    (label_def s (b.comp r) (c.comp r) v j)

theorem order_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun u => Ordered (p u) (q u) (l u)) := by
  refine allObj s ?_
  intro Y Δ π m x i
  refine allObj s ?_
  intro Z Θ ρ n y j
  let r := (m.trans n).ground B
  let v := i.comp (n.ground B)
  refine (Defined.arithmetic s ((a.comp r).entry v j)).imp (exObj s ?_)
  intro T Ξ σ t z k
  refine exObj s ?_
  intro D Ψ τ u w h
  let g := (t.trans u).ground B
  let l := k.comp (u.ground B)
  exact (label_def s ((b.comp r).comp g) ((c.comp r).comp g) (v.comp g) l).and
    ((label_def s ((b.comp r).comp g) ((c.comp r).comp g) (j.comp g) h).and
      (Defined.arithmetic s (l.mem h)))

#print axioms order_def
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
