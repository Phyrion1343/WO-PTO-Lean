import OneYTruth.WeakTR.PortTreeShape

/-! The singleton root case and propagation to a retained root. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

variable {V₀ V₁ : Price A} {ht : ℕ} {M₀ M₁ M₂ : Obj A}

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
    (tgt : Frame e p₁ f' l₁) (mk₁ : MarkedBy e l₁ c)
include src mk₀ tgt mk₁
variable (rw₀ : Rewrite d p₀ l₀ e p₁ l₁ x)
include rw₀

theorem Plan.root_drop (pl : Plan c 2 V₀ T) (r : SmallTree d p₀)
    (p : V₀ d p₀ l₀ (zero A) y) (q : V₀ e p₁ l₁ (zero A) z) : mem z y := by
  rcases at_zero (member_ord src.tree.ord rw₀.cut) with h|h
  · subst x
    rcases rw₀ with ⟨_,ne,_⟩|⟨_,_,_,_,_,ex,_,sm,ed,lab⟩
    · exact (ne rfl).elim
    exact pl.copy_less s src mk₀ tgt mk₁ sm ed lab (sm.original s sm.first) ex.2.1 p q
  exact pl.down s src mk₀ tgt mk₁ rw₀ (r.depth src) h (r.path src rw₀.cut) p q

omit src mk₀ tgt mk₁ rw₀ in
theorem smallTree_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) :
    Defined B Γ (fun τ => SmallTree (p τ) (q τ)) := by
  exact (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem d₀))
    (Defined.and (rooted_def s p₀ d₀)
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).mem (d₀.comp ((m1.trans (m2.trans m3)).ground B))))
        (Defined.imp (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))
        (Defined.imp (Defined.arithmetic s ((p₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
        (Defined.arithmetic s (h3.eq (Expr.const _ (zero A))))))))))


def Eligible (c x : Obj A) :=
  BoundedMarks c x ∧ ∃ d p f l, x = Diagram d p f l ∧ Frame d p f l ∧ SmallTree d p

def RootPrice (V₀ : Price A) (x y : Obj A) :=
  ∃ d p f l, x = Diagram d p f l ∧ V₀ d p l (zero A) y

omit src mk₀ tgt mk₁ rw₀ in
theorem eligible_low (c₀ : Shown B Γ p) (x₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Eligible (p τ) (q τ)) := by
  exact (Defined.and (boundedMarks_low s c₀ x₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
        (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
        (smallTree_low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)))))))

omit src mk₀ tgt mk₁ rw₀ in
theorem rootPrice_low (pl : Plan c 2 V₀ T) (x₀ : Shown B Γ p) (y₀ : Shown B Γ q) :
    Defined B Γ (fun τ => RootPrice V₀ (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (pl.low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) h4 (Expr.const _ (zero A)) (y₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))


#print axioms Plan.root_drop
#print axioms rootPrice_low

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
