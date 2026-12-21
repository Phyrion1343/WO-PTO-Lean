import OneYTruth.WeakTR.PortTreeAgree

/-! The finite tower of summand indices used for static tree prices. -/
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

abbrev Price (A : Numbers B) := Obj A → Obj A → Obj A → Class₂ A

def Low (R₀ : Price A) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {d p l i z : X → Obj A},
    Shown B Γ d → Shown B Γ p → Shown B Γ l → Shown B Γ i → Shown B Γ z →
      Defined B Γ (fun τ => R₀ (d τ) (p τ) (l τ) (i τ) (z τ))

def Leaf : Price A := fun _ _ l => MarkAt l

def Child (V₀ : Price A) (d p l i j z : Obj A) :=
  lookup p j i ∧ V₀ d p l j z

def Raise (V₀ : Price A) (op : Class₂ A) (g : Obj A) : Price A :=
  fun d p l i z => ∃ x m, Sum op (Child V₀ d p l i) d x ∧ MarkAt l i m ∧
    lookup g (pair x m) z

/-- A tree price is its exponent. At each height use the previous exponents
as the summands' indices, and take the lexicographic product with the marks. -/
inductive Plan (c : Obj A) : ℕ → Price A → Obj A → Prop
  | leaf : Plan c 0 Leaf c
  | rise {n : ℕ} {U : Price A} {T cap g k : Obj A} {op : Class₂ A}
      (prev : Plan c n U T) (bank : Bank op T (zero A) cap)
      (scale : ProductScale cap c g k) : Plan c (n+1) (Raise U op g) k

theorem plan (o : IsOrd c) (n : ℕ) : ∃ V₀ T, Plan c n V₀ T := by
  induction n with
  | zero => exact ⟨_,_,.leaf⟩
  | succ n ih =>
    obtain ⟨_,T,p⟩ := ih
    have r : IsOrd T := by
      cases p with
      | leaf => exact o
      | rise _ _ k => exact k.ord
    obtain ⟨_,_,b⟩ := Spacing.bank s r (zero_ord A)
    obtain ⟨_,_,k⟩ := product_scale s b.cap o b.start
    exact ⟨_,_,.rise p b k⟩

variable {V₀ V₁ : Price A}

omit [Nonempty N] [Nonempty R] in
theorem Low.child (u : Low V₀) (d p l i : Obj A) : WRel (Child V₀ d p l i) :=
  fun j k => (Defined.arithmetic s ((Expr.const _ p).entry j (.const _ i))).and
    (u (.const _ d) (.const _ p) (.const _ l) j k)

theorem child_jump_low (p₀' : WRel op) (r₀' : Low V₀) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (i₀ : Shown B Γ β) (a₀ : Shown B Γ γ) (b₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Jump op (Child V₀ (p τ) (q τ) (l τ) (α τ)) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.or (Defined.and (by
        refine allObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (Defined.neg (Defined.and (Defined.arithmetic s ((p₀.comp (m1.ground B)).entry (i₀.comp (m1.ground B)) (x₀.comp (m1.ground B))))
          (r₀' (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1))))
      (Defined.arithmetic s (a₀.eq b₀)))
    (by
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (Defined.and (Defined.arithmetic s ((p₀.comp (m2.ground B)).entry (i₀.comp (m2.ground B)) (x₀.comp (m2.ground B))))
          (r₀' (d₀.comp (m2.ground B)) (p₀.comp (m2.ground B)) (l₀.comp (m2.ground B)) (i₀.comp (m2.ground B)) h2))
        (p₀' h2 ((a₀.comp (m2.ground B)).pair (b₀.comp (m2.ground B)))))))

theorem child_test_low (p₀' : WRel op) (r₀' : Low V₀) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (f₀ : Shown B Γ β) :
    Defined B Γ (fun τ => TallyTest op (Child V₀ (p τ) (q τ) (l τ) (α τ)) (p τ) (β τ)) := by
  exact (Defined.and (Defined.arithmetic s (f₀.entry (Expr.const _ (zero A)) (Expr.const _ (zero A))))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))
        (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) h3))
        (Defined.arithmetic s ((h2.comp (m3.ground B)).eq h3)))))
    (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (Defined.arithmetic s ((h4.comp (m5.ground B)).mem (d₀.comp ((m4.trans m5).ground B))))
        (Defined.imp (Defined.arithmetic s (h5.mem (Expr.const _ (omega A))))
        (Defined.imp (Register.later_def s (h4.comp (m5.ground B)) h5)
        (by
          refine allObj s ?_
          intro X6 C6 π6 m6 v6 h6
          exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m4.trans (m5.trans m6)).ground B)).entry (h4.comp ((m5.trans m6).ground B)) h6))
            (by
              refine exObj s ?_
              intro X7 C7 π7 m7 v7 h7
              exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).entry (h5.comp ((m6.trans m7).ground B)) h7))
                (child_jump_low s (op:=op) (V₀:=V₀) p₀' r₀' (d₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (p₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (l₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (x₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h6.comp (m7.ground B)) h7)))))))))))

#print axioms plan
#print axioms child_test_low

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
