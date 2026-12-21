import OneYTruth.WeakTR.PortDivide

/-! Internal specification of the ordinal translation c+η ↦ u+η in §1.4. -/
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


def ScaleTest (a b g t : Obj A) :=
  IsOrd t ∧ Le a t ∧ (∀ i, mem i b → ∃ x, lookup g (pair (tag₁ A) i) x) ∧
  (∀ i x, lookup g (pair (tag₁ A) i) x → mem i b ∧ Le a x ∧ mem x t) ∧
  (∀ i x y, lookup g (pair (tag₁ A) i) x → lookup g (pair (tag₁ A) i) y → x = y) ∧
  (∀ i j x y, lookup g (pair (tag₁ A) i) x → lookup g (pair (tag₁ A) j) y →
    (mem x y ↔ mem i j)) ∧
  ∀ x, Le a x → mem x t → ∃ i, lookup g (pair (tag₁ A) i) x

def PositionsTest (a g b : Obj A) :=
  Graph.OnDomain (SetTree.V A) g a ∧ Graph.Onto (SetTree.V A) g b ∧
    ∀ x i, lookup g x i → ∀ j, mem j i ↔ ∃ y, mem y a ∧ mem y x ∧ lookup g y j

def HeatingTest (c d u g t a b w : Obj A) :=
  InPort c d ∧ IsOrd d ∧ Le c u ∧ (∀ x, mem x a ↔ Le c x ∧ Le x d) ∧
    PositionsTest a g b ∧ ScaleTest u b t w

theorem scale_test_low (a₀ : Shown B Γ p) (b₀ : Shown B Γ q) (g₀ : Shown B Γ l) (t₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ScaleTest (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (Defined.arithmetic s (t₀.ordinal))
    (Defined.and (le_def s a₀ t₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (b₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry ((Expr.const _ (tag₁ A)).pair (h1.comp (m2.ground B))) h2)))))
    (Defined.and (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m3.trans m4).ground B)).entry ((Expr.const _ (tag₁ A)).pair (h3.comp (m4.ground B))) h4))
        (Defined.and (Defined.arithmetic s ((h3.comp (m4.ground B)).mem (b₀.comp ((m3.trans m4).ground B))))
          (Defined.and (le_def s (a₀.comp ((m3.trans m4).ground B)) h4)
          (Defined.arithmetic s (h4.mem (t₀.comp ((m3.trans m4).ground B))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m5.trans (m6.trans m7)).ground B)).entry ((Expr.const _ (tag₁ A)).pair (h5.comp ((m6.trans m7).ground B))) (h6.comp (m7.ground B))))
        (Defined.imp (Defined.arithmetic s ((g₀.comp ((m5.trans (m6.trans m7)).ground B)).entry ((Expr.const _ (tag₁ A)).pair (h5.comp ((m6.trans m7).ground B))) h7))
        (Defined.arithmetic s ((h6.comp (m7.ground B)).eq h7)))))
    (Defined.and (by
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry ((Expr.const _ (tag₁ A)).pair (h8.comp ((m9.trans (m10.trans m11)).ground B))) (h10.comp (m11.ground B))))
        (Defined.imp (Defined.arithmetic s ((g₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry ((Expr.const _ (tag₁ A)).pair (h9.comp ((m10.trans m11).ground B))) h11))
        (Defined.iff (Defined.arithmetic s ((h10.comp (m11.ground B)).mem h11))
          (Defined.arithmetic s ((h8.comp ((m9.trans (m10.trans m11)).ground B)).mem (h9.comp ((m10.trans m11).ground B))))))))
    (by
      refine allObj s ?_
      intro X12 C12 π12 m12 v12 h12
      exact (Defined.imp (le_def s (a₀.comp (m12.ground B)) h12)
        (Defined.imp (Defined.arithmetic s (h12.mem (t₀.comp (m12.ground B))))
        (by
          refine exObj s ?_
          intro X13 C13 π13 m13 v13 h13
          exact (Defined.arithmetic s ((g₀.comp ((m12.trans m13).ground B)).entry ((Expr.const _ (tag₁ A)).pair h13) (h12.comp (m13.ground B))))))))))))))

theorem positions_test_low (a₀ : Shown B Γ p) (g₀ : Shown B Γ q) (b₀ : Shown B Γ l) :
    Defined B Γ (fun τ => PositionsTest (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.arithmetic s (g₀.domain a₀))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.iff (Defined.arithmetic s (h1.mem (b₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          exact (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry h2 (h1.comp (m2.ground B)))))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m3.trans m4).ground B)).entry (h3.comp (m4.ground B)) h4))
        (by
          refine allObj s ?_
          intro X5 C5 π5 m5 v5 h5
          exact (Defined.iff (Defined.arithmetic s (h5.mem (h4.comp (m5.ground B))))
            (by
              refine exObj s ?_
              intro X6 C6 π6 m6 v6 h6
              exact (Defined.and (Defined.arithmetic s (h6.mem (a₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B))))
                (Defined.and (Defined.arithmetic s (h6.mem (h3.comp ((m4.trans (m5.trans m6)).ground B))))
                (Defined.arithmetic s ((g₀.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).entry h6 (h5.comp (m6.ground B)))))))))))))

theorem heating_test_low (c₀ : Shown B Γ p) (d₀ : Shown B Γ q) (u₀ : Shown B Γ l) (g₀ : Shown B Γ α) (t₀ : Shown B Γ β) (a₀ : Shown B Γ γ) (b₀ : Shown B Γ δ) (w₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => HeatingTest (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.and (span_def s (Expr.const _ (zero A)) d₀ c₀)
    (Defined.and (Defined.arithmetic s (d₀.ordinal))
    (Defined.and (le_def s c₀ u₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.iff (Defined.arithmetic s (h1.mem (a₀.comp (m1.ground B))))
        (Defined.and (le_def s (c₀.comp (m1.ground B)) h1)
          (le_def s h1 (d₀.comp (m1.ground B))))))
    (Defined.and (positions_test_low s a₀ g₀ b₀)
    (scale_test_low s u₀ b₀ t₀ w₀))))))


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem scale_iff : ScaleTest a b g t ↔ SumScale a b g t := by
  constructor
  · rintro ⟨o,l,r,p,q,h,v⟩
    exact ⟨o,l,r,fun _ _ => p _ _,fun _ _ _ => q _ _ _,fun _ _ _ _ => h _ _ _ _,v⟩
  exact fun r => ⟨r.ord,r.start,r.total,fun _ _ h => r.bound h,fun _ _ _ h => r.single h,
    fun _ _ _ _ h => r.less h,r.onto⟩

omit [Nonempty N] [Nonempty R] in
theorem heating_iff : HeatingTest c d u g t a b w ↔ Heating c d u g t a b w := by
  constructor
  · rintro ⟨p,o,q,x,⟨y,z,l⟩,k⟩
    refine ⟨p,o,q,x,⟨y,z,l⟩,?_,scale_iff.mp k⟩
    refine ⟨fun i j => Defined.arithmetic s (i.mem j),fun _ _ => SetTree.irrefl _,
      fun _ _ i j => SetTree.Build.compare _ _ (((x _).mp i).2.ord o)
        (((x _).mp j).2.ord o),fun _ _ _ _ _ y i j => (((x _).mp y).2.ord o).1 _ j _ i,?_⟩
    intro z _ u
    obtain ⟨i,k,y⟩ := SetTree.regular z u
    exact ⟨_,k,fun _ p l => y _ l p⟩
  intro p
  exact ⟨p.pivot,p.ord,p.add,p.source,⟨p.index.domain,p.index.onto,p.index.predecessors⟩,
    scale_iff.mpr p.scale⟩

#print axioms heating_iff
#print axioms heating_test_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
