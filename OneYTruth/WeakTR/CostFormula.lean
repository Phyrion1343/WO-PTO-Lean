import OneYTruth.WeakTR.CostGraph

/-! Quantification of the cost graph uses only numbers, reals and the previously constructed parameter classes. -/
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

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

theorem succ_set_def (a : Shown B Γ p) (b : Shown B Γ q) :
    Defined B Γ (fun v => SuccSet (p v) (q v)) := by
  refine allObj s ?_
  intro Y Δ π m x i
  let l := m.ground B
  exact (Defined.arithmetic s (i.mem (b.comp l))).iff
    ((Defined.arithmetic s (i.mem (a.comp l))).or (Defined.arithmetic s (i.eq (a.comp l))))

theorem respects_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun u => Respects (p u) (q u) (l u)) := by
  refine allObj s ?_
  intro Y Δ π m x i
  refine allObj s ?_
  intro Z Θ ρ n y j
  let r := (m.trans n).ground B
  let v := i.comp (n.ground B)
  refine (Defined.arithmetic s (v.mem j)).imp ((Defined.arithmetic s (j.mem (a.comp r))).imp (exObj s ?_))
  intro T Ξ σ t z k
  refine exObj s ?_
  intro D Ψ τ u w h
  let g := (t.trans u).ground B
  let l := k.comp (u.ground B)
  exact (label_def s ((b.comp r).comp g) ((c.comp r).comp g) (v.comp g) l).and
    ((label_def s ((b.comp r).comp g) ((c.comp r).comp g) (j.comp g) h).and
      (Defined.arithmetic s (l.mem h)))

theorem cert_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun v => Cert s (p v) (q v) (l v)) := by
  refine (Defined.arithmetic s c.ordinal).and (exObj s ?_)
  intro Y Δ π m d i
  refine exObj s ?_
  intro Z Θ ρ n g j
  let r := (m.trans n).ground B
  let v := i.comp (n.ground B)
  let u := b.comp r
  let w := c.comp r
  exact (succ_set_def s u v).and ((total_def s v j w).and
    ((label_def s j w u w).and ((respects_def s v j w).and
      (internal_def s (H:=fun _ => Rels s A)
        (fun _ t k => (language s A).archive_def s t k) (a.comp r) j w))))

#print axioms cert_def
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
