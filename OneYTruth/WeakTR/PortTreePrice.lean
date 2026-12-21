import OneYTruth.WeakTR.PortTreePlan

/-! Each node has one exponent inside its fixed height bound. -/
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

theorem low_raise (p₀' : WRel op) (r₀' : Low V₀) (g : Obj A) : Low (Raise V₀ op g) := by
  intro X Γ d p l i z d₀ p₀ l₀ i₀ z₀
  have low : Defined B Γ (fun τ => ∃ x m, (∃ f, TallyTest op
      (Child V₀ (d τ) (p τ) (l τ) (i τ)) (d τ) f ∧ lookup f (d τ) x) ∧
      MarkAt (l τ) (i τ) m ∧ lookup g (pair x m) (z τ)) := by
    exact (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (Defined.and (child_test_low s (op:=op) (V₀:=V₀) p₀' r₀' (d₀.comp ((m1.trans (m2.trans m3)).ground B)) (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)) h3)
            (Defined.arithmetic s (h3.entry (d₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B))))))
        (Defined.and (markAt_def s (l₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) h2)
        (Defined.arithmetic s ((Expr.const _ g).entry ((h1.comp (m2.ground B)).pair h2) (z₀.comp ((m1.trans m2).ground B)))))))
  exact low.congr (by intro τ; simp only [Raise,Sum,tally_iff])

variable (scale₀ : Plan c ht V₀ T)
include scale₀

theorem Plan.low : Low V₀ := by
  induction scale₀ with
  | leaf => exact fun _ _ l i z => markAt_def s l i z
  | rise _ bank _ ih => exact low_raise s bank.wide ih _

variable (src : Frame d p₀ f l₀) (mk₀ : MarkedBy d l₀ c)
include src mk₀

theorem Plan.valid : Valid (V₀ d p₀ l₀) d T := by
  induction scale₀ with
  | leaf =>
    exact ⟨(Plan.leaf (c:=c)).low s (.const _ d) (.const _ p₀) (.const _ l₀),
      fun _ _ _ _ p q => MarkAt.unique src.data.single p q,fun _ _ n => mk₀.2.2 _ _ n⟩
  | rise prev bank scale ih =>
    refine ⟨(Plan.rise prev bank scale).low s (.const _ d) (.const _ p₀) (.const _ l₀),?_,?_⟩
    · rintro i _ _ _ ⟨_,_,a,b,k⟩ ⟨_,_,a',b',k'⟩
      have v : Valid (Child _ d p₀ l₀ i) d _ :=
        ⟨Low.child s (prev.low s) _ _ _ _,
          fun _ _ _ n h t => ih.single n h.2 t.2,fun _ _ n h => ih.small n h.2⟩
      obtain rfl := a.single s src.size bank v a'
      obtain rfl := b.unique src.data.single b'
      exact scale.single _ _ _ _ k k'
    rintro i j n ⟨_,_,_,_,q⟩
    exact scale.bound _ _ _ q

theorem Plan.children (i : Obj A) : Valid (Child V₀ d p₀ l₀ i) d T := by
  have h := scale₀.valid s src mk₀
  exact ⟨Low.child s (scale₀.low s) _ _ _ _,fun _ _ _ n a b => h.single n a.2 b.2,
    fun _ _ n a => h.small n a.2⟩

theorem Plan.price (n : mem i d) : ∃ v, V₀ d p₀ l₀ i v := by
  cases scale₀ with
  | leaf => exact src.mark n
  | rise prev bank scale =>
    obtain ⟨_,x,h⟩ := total_sum s bank (prev.children s src mk₀ i) src.size
    obtain ⟨_,k⟩ := src.mark n
    obtain ⟨v,z⟩ := scale.total _ _ h (mk₀.2.2 _ _ n k)
    exact ⟨v,_,_,x,k,z⟩

#print axioms Plan.price

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
