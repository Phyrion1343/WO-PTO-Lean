import OneYTruth.WeakTR.StaticLabels

/-! The static representation is a low formula, uniformly in the real ordinal chosen as price bound. -/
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

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

theorem floor_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l)
    (d : Shown B Γ v₁) :
    Defined B Γ (fun z => Floor (p z) (q z) (l z) (v₁ z)) := by
  refine allObj s ?_
  intro Y Δ π m x i
  refine (Defined.arithmetic s (i.mem (a.comp (m.ground B)))).imp (allObj s ?_)
  intro Z Θ ρ n y j
  let r := (m.trans n).ground B
  exact (label_def s (b.comp r) (c.comp r) (i.comp (n.ground B)) j).imp
    (Defined.arithmetic s ((d.comp r).mem j))

theorem ledger_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun z => Ledger s (p z) (q z) (l z)) := by
  refine allObj s ?_
  intro Y Δ π m i h
  refine allObj s ?_
  intro Z Θ ρ n x j
  refine allObj s ?_
  intro T Ξ σ k y t
  let r := ((m.trans n).trans k).ground B
  let f := h.comp ((n.trans k).ground B)
  let v := j.comp (k.ground B)
  refine (Defined.arithmetic s ((a.comp r).entry f (v.pair t))).imp (exObj s ?_)
  intro W Ψ τ e x' h'
  refine exObj s ?_
  intro D Ω υ z y' j'
  let g := (e.trans z).ground B
  let h₀ := h'.comp (z.ground B)
  let d₀ := (b.comp r).comp g
  let l₀ := (c.comp r).comp g
  exact (label_def s d₀ l₀ (v.comp g) h₀).and ((label_def s d₀ l₀ (t.comp g) j').and
    ((language s A).edge_def s (f.comp g) h₀ j'))

theorem value_def (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l)
    (d : Shown B Γ v₁) :
    Defined B Γ (fun z => ValueAt s (p z) (q z) (l z) (v₁ z)) := by
  refine (Defined.arithmetic s d.ordinal).and (exObj s ?_)
  intro Y Δ π m k h
  refine exObj s ?_
  intro Z Θ ρ n g j
  let r := (m.trans n).ground B
  let v := h.comp (n.ground B)
  let w := d.comp r
  exact (succ_set_def s (c.comp r) v).and ((total_def s v j w).and
    ((label_def s j w (c.comp r) w).and ((respects_def s v j w).and
      ((floor_def s v j w (a.comp r)).and (ledger_def s (b.comp r) j w)))))

#print axioms value_def
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
