import OneYTruth.WeakTR.PortGraftMaps

/-! The actual arity, numbering, three tables and resulting state of one substitution. -/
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


def GraftEdges (p q u g r : Obj A) := Encodes (Graft p q u g) r
def GraftData (l t u g e r : Obj A) := Exact (CarryData l t u g) e r
def GraftWords (f t u g a h e r : Obj A) := Exact (CarryWord f t u g a h) e r

def Install (p f l u a y z : Obj A) :=
  ∃ d q w t g e h r v m, y = Diagram d q w t ∧ Template a d q w t ∧
    ScaleTest u d g e ∧ lookup f u h ∧ z = Diagram e r v m ∧ GraftEdges p q u g r ∧
    GraftData l t u g e m ∧ GraftWords f w u g a h e v

theorem graftEdges_def (p₀ : Shown B Γ p) (q₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (r₀ : Shown B Γ β) :
    Defined B Γ (fun τ => GraftEdges (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (graft_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (q₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)))))

theorem graftData_def (l₀ : Shown B Γ p) (b₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (e₀ : Shown B Γ β) (r₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => GraftData (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (e₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (carryData_def s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (b₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))

theorem graftWords_def (f₀ : Shown B Γ p) (b₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (a₀ : Shown B Γ β) (h₀ : Shown B Γ γ) (e₀ : Shown B Γ δ) (r₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => GraftWords (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (e₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (carryWord_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (b₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (a₀.comp ((m1.trans (m2.trans m3)).ground B)) (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))

theorem install_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) (a₀ : Shown B Γ β) (y₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Install (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    refine exObj s ?_
    intro X7 C7 π7 m7 v7 h7
    refine exObj s ?_
    intro X8 C8 π8 m8 v8 h8
    refine exObj s ?_
    intro X9 C9 π9 m9 v9 h9
    refine exObj s ?_
    intro X10 C10 π10 m10 v10 h10
    exact (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10)))))))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))).ground B)).pair ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10)))))).ground B)).pair (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))).ground B)))))))
      (Defined.and (template_def s (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10)))))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10)))))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))).ground B)))
      (Defined.and (scale_test_low s (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10)))))))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans m10)))).ground B)) (h6.comp ((m7.trans (m8.trans (m9.trans m10))).ground B)))
      (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)).entry (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h7.comp ((m8.trans (m9.trans m10)).ground B))))
      (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)).eq ((h6.comp ((m7.trans (m8.trans (m9.trans m10))).ground B)).pair ((h8.comp ((m9.trans m10).ground B)).pair ((h9.comp (m10.ground B)).pair h10)))))
      (Defined.and (graftEdges_def s (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans m10)))).ground B)) (h8.comp ((m9.trans m10).ground B)))
      (Defined.and (graftData_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans m10)))).ground B)) (h6.comp ((m7.trans (m8.trans (m9.trans m10))).ground B)) h10)
      (graftWords_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10)))))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans m10)))).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans m10))))))))).ground B)) (h7.comp ((m8.trans (m9.trans m10)).ground B)) (h6.comp ((m7.trans (m8.trans (m9.trans m10))).ground B)) (h9.comp (m10.ground B)))))))))))


theorem graftEdges_rel (p q u g : Obj A) : WRel (Graft p q u g) :=
  fun v w => graft_def s (.const _ _) (.const _ _) (.const _ _) (.const _ _) v w

theorem carryData_rel (l t u g : Obj A) : WRel (CarryData l t u g) :=
  fun v w => carryData_def s (.const _ _) (.const _ _) (.const _ _) (.const _ _) v w

theorem carryWord_rel (f t u g a h : Obj A) : WRel (CarryWord f t u g a h) :=
  fun v w => carryWord_def s (.const _ _) (.const _ _) (.const _ _) (.const _ _)
    (.const _ _) (.const _ _) v w

#print axioms install_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
