import OneYTruth.WeakTR.Stages

/-! Every local partial solution agrees with the full ambient class on its closed initial segment. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Stages
variable {D R₀ : Real A} {G : Obj A}


variable {p₀ : Rule A} {Γ₀ : Set (X → Obj A)} {g u : X → Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem good_def (d : Visible p₀) (l : L t) (o : Order D R₀ G) :
    Relative.Binary (Good D G t p₀) := by
  intro X Γ f i a b
  refine Relative.allMem (.const D.property) ?_
  intro Y Δ π m j k
  refine ((Relative.Def.eq k (b.comp m)).or
    (Relative.Def.entry (.const o.inside) k (b.comp m))).imp (Relative.allMem (.const l) ?_)
  intro Z Θ ρ n x h
  exact (Relative.Def.subset h (.const (omega_L _))).imp
    ((Relative.Def.entry (a.comp (m.trans n)) (k.comp n) h).iff (d (a.comp (m.trans n)) (k.comp n) h))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem uni_def (d : Visible p₀) (l : L t) (o : Order D R₀ G) :
    Relative.Binary (unionOf D G t p₀) := by
  intro X Γ i x a b
  refine Relative.exL ?_
  intro Y Δ π m f k
  exact (good_def d l o k (a.comp m)).and (Relative.Def.entry k (a.comp m) (b.comp m))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem exists_def (d : Visible p₀) (l : L t) (o : Order D R₀ G) :
    Relative.Unary (available D G t p₀) := by
  intro X Γ i a
  refine Relative.exL ?_
  intro Y Δ π m f k
  exact good_def d l o k (a.comp m)

theorem agreement (o : Order D R₀ G) (d : WRel J) (c : Fits D G t J p₀)
    (h : mem i (unbox A D)) (l : L f) (g : Good D G t p₀ f i) :
    ∀ j, mem j (unbox A D) → UpTo G i j → ∀ x, mem x t → IsReal x →
      (J j x ↔ Entry f j x) := by
  let P (j : Obj A) := UpTo G i j → ∀ x, mem x t → IsReal x → (J j x ↔ Entry f j x)
  have a : Wide P := by
    intro X Γ j p
    refine (Defined.arithmetic s (((p.eq (.const _ i))).or
      ((Expr.const _ G).entry p (.const _ i)))).imp (allObj s ?_)
    intro Y Δ π m x q
    exact (Defined.arithmetic s (q.mem (.const _ t))).imp
      ((Defined.arithmetic s (q.subset (.const _ (omega A)))).imp
        ((d (p.comp (m.ground B)) q).iff
          (Defined.arithmetic s ((Expr.const _ f).entry (p.comp (m.ground B)) q))))
  refine o.induct s (P:=P) a ?_
  intro j b ih u x e w
  have q : Prior D G t J f j := fun k y z => ih _ y z (.inr (o.restrict h b u y z))
  exact (c f l j b q x e w).trans (g _ b u _ e w).symm

#print axioms agreement
end Stages

end Inner

end OneY.WeakTR.Source
