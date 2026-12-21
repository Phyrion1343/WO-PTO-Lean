import OneYTruth.WeakTR.PortVisible

/-! Existence and internal tests for the unique rightmost action site. -/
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

theorem bare_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Bare (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (Register.later_def s u₀ d₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (trace_parent_def s (p₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) h1)
        (markAt_def s (l₀.comp (m1.ground B)) h1 (Expr.const _ (zero A))))))

theorem exposed_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (m₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Exposed (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (Register.later_def s h1 (d₀.comp (m1.ground B)))
        (trace_parent_def s (p₀.comp (m1.ground B)) h1 (x₀.comp (m1.ground B)))))
    (Defined.and (markAt_def s l₀ x₀ m₀)
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem m₀))
    (by
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (trace_parent_def s (p₀.comp (m2.ground B)) (x₀.comp (m2.ground B)) h2)
        (Defined.imp ((Defined.arithmetic s (h2.eq (x₀.comp (m2.ground B))))).neg
        (markAt_def s (l₀.comp (m2.ground B)) h2 (Expr.const _ (zero A)))))))))

theorem markedBy_def (d₀ : Shown B Γ p) (l₀ : Shown B Γ q) (b₀ : Shown B Γ l) :
    Defined B Γ (fun τ => MarkedBy (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.arithmetic s (b₀.ordinal))
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem b₀))
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
        (Defined.imp (markAt_def s (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
        (Defined.arithmetic s (h2.mem (b₀.comp ((m1.trans m2).ground B)))))))))

theorem erase_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) (y₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Erase (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans m3)).ground B)).eq ((u₀.comp ((m1.trans (m2.trans m3)).ground B)).pair ((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)))))
      (Defined.and (exact_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)))
      (Defined.and (exact_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
      (exact_def s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) h3)))))


theorem visible (r : Frame d p₀ f l₀) (l : MarkedBy d l₀ b) (n : mem (zero A) d) :
    (∃ u, Bare d p₀ l₀ u) ∨ ∃ x m, Exposed d p₀ l₀ x m := by
  obtain ⟨u,v⟩ := precedes r.size n
  let P (i : Obj A) := Trace (lookup p₀) u i ∧ ¬MarkAt l₀ i (zero A)
  have w : Wide P := fun i => (trace_parent_def s (.const _ _) (.const _ _) i).and
    (markAt_def s (.const _ _) i (.const _ _)).neg
  by_cases h : Bare d p₀ l₀ u
  · exact .inl ⟨_,h⟩
  have y : ∃ i, IsOrd i ∧ P i := by
    by_contra g
    apply h
    refine ⟨v,fun i m => ?_⟩
    exact Classical.byContradiction fun q =>
      g ⟨i,member_ord r.tree.ord (m.inside v.1 r.tree.inside),m,q⟩
  obtain ⟨i,o,⟨a,c⟩,k⟩ := Wide.minimal s (P:=P) w y
  have z := a.inside v.1 r.tree.inside
  obtain ⟨m,q⟩ := r.mark z
  have m₀ := (at_zero (member_ord l.1 (l.2.2 _ _ z q))).resolve_left
    (fun e => c (e.symm ▸ q))
  refine .inr ⟨i,m,⟨_,v,a⟩,q,m₀,?_⟩
  intro j p ne
  have h₀ := (p.le s r.tree.inside z o r.tree.back).resolve_right ne
  exact Classical.byContradiction fun b => k j h₀ ⟨a.trans p,b⟩

#print axioms visible
#print axioms erase_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
