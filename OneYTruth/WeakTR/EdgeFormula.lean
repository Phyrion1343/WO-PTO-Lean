import OneYTruth.WeakTR.LabelFormula

/-! The request distinguishes an internal variable price from a frozen terminal price. -/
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

theorem internal_def (h : Family B Γ H) (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun u => Internal (H u) (p u) (q u) (l u)) := by
  refine allObj s ?_
  intro Y Δ π m i d
  refine allObj s ?_
  intro Z Θ ρ n x e
  refine allObj s ?_
  intro T Ξ σ t y f
  let r := (m.trans n).trans t
  let g := r.ground B
  let v := d.comp ((n.trans t).ground B)
  let w := e.comp (t.ground B)
  refine (Defined.arithmetic s ((a.comp g).entry v (w.pair f))).imp (exObj s ?_)
  intro D Ψ τ u j k
  refine exObj s ?_
  intro F Ω υ l p z
  refine exObj s ?_
  intro G Λ φ o q y
  let n := (u.trans l).trans o
  let a := n.ground B
  let B₀ := (b.comp g).comp a
  let C₀ := (c.comp g).comp a
  let i' := k.comp ((l.trans o).ground B)
  let x' := z.comp (o.ground B)
  exact (label_def s B₀ C₀ (v.comp a) i').and
    ((label_def s B₀ C₀ (w.comp a) x').and
      ((label_def s B₀ C₀ (f.comp a) y).and (h (r.trans n) y (i'.pair x'))))

theorem ends_def (h : Family B Γ H) (a : Shown B Γ p) (b : Shown B Γ q)
    (c : Shown B Γ l) (d : Shown B Γ v₁) :
    Defined B Γ (fun u => Ends (H u) (p u) (q u) (l u) (v₁ u)) := by
  refine allObj s ?_
  intro Y Δ π m i k
  refine allObj s ?_
  intro Z Θ ρ n x t
  let r := m.trans n
  let g := r.ground B
  let v := k.comp (n.ground B)
  refine (Defined.arithmetic s ((b.comp g).entry v t)).imp
    ((Defined.arithmetic s (v.mem (a.comp g))).and (exObj s ?_))
  intro T Ξ σ u y e
  let w := (r.trans u).ground B
  exact (label_def s (c.comp w) (d.comp w) (t.comp (u.ground B)) e).and
    (h (r.trans u) (v.comp (u.ground B)) e)

set_option maxHeartbeats 1400000 in
theorem check_def (h : Family B Γ H) (k : Family B Γ E)
    (a : Shown B Γ p) (b : Shown B Γ q) (c : Shown B Γ l) :
    Defined B Γ (fun u => check (H u) (E u) (p u) (q u) (l u)) := by
  refine exObj s ?_
  intro Y Δ π m d i
  refine exObj s ?_
  intro Z Θ ρ n f j
  refine exObj s ?_
  intro T Ξ σ t r x
  refine exObj s ?_
  intro D Ψ τ u e y
  refine exObj s ?_
  intro F Ω υ v z l
  refine exObj s ?_
  intro G Λ φ o g w
  let α := v.trans o
  let β := u.trans α
  let γ := t.trans β
  let δ := n.trans γ
  let ε := m.trans δ
  let s₁ := i.comp (δ.ground B)
  let s₂ := j.comp (γ.ground B)
  let s₃ := x.comp (β.ground B)
  let s₄ := y.comp (α.ground B)
  let s₅ := l.comp (o.ground B)
  let C := c.comp (ε.ground B)
  let μ := π ∘ (ρ ∘ (σ ∘ (τ ∘ (υ ∘ φ))))
  exact (Defined.arithmetic s ((b.comp (ε.ground B)).eq
    ((s₁.pair s₂).pair (s₃.pair (s₄.pair s₅))))).and
      ((total_def s s₁ w C).and ((pins_def s s₂ w C).and ((order_def s s₃ w C).and
        ((internal_def s (H:=H ∘ μ) (Spacing.reindex (G:=H) h ε) s₄ w C).and
          (ends_def s (H:=E ∘ μ) (Spacing.reindex (G:=E) k ε)
            (a.comp (ε.ground B)) s₅ w C)))))

def language (s : Source.Model true B) (A : Numbers B) : Language A where
  check := check
  localize _ := localize
  low := by
    intro X Γ J K p q w h k a b c
    exact check_def s (H:=J) (E:=K) h k a b c

#print axioms language
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
