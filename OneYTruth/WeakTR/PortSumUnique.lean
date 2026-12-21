import OneYTruth.WeakTR.PortHeightScale

/-! Uniqueness of translations, and comparison of neighboring copies. -/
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

variable (scale₀ : SumScale c a g d) (scale₁ : SumScale c b h e)
include scale₀ scale₁

theorem agree_scales (oa : IsOrd a) (ob : IsOrd b) (p : lookup g (pair (tag₁ A) i) v)
    (q : lookup h (pair (tag₁ A) i) w) : v = w := by
  let P (i : Obj A) := ∀ v w, lookup g (pair (tag₁ A) i) v →
    lookup h (pair (tag₁ A) i) w → v = w
  have low : Wide P := by
    intro X Γ z l
    exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((Expr.const _ g).entry ((Expr.const _ (tag₁ A)).pair (l.comp ((m1.trans m2).ground B))) (h1.comp (m2.ground B))))
      (Defined.imp (Defined.arithmetic s ((Expr.const _ h).entry ((Expr.const _ (tag₁ A)).pair (l.comp ((m1.trans m2).ground B))) h2))
      (Defined.arithmetic s ((h1.comp (m2.ground B)).eq h2)))))
  have t : P i := by
    refine Wide.induct s (P:=P) low ?_ i
    intro i ih v w p q
    have v₀ := member_ord scale₀.ord (scale₀.bound p).2.2
    have w₀ := member_ord scale₁.ord (scale₁.bound q).2.2
    rcases SetTree.Build.compare _ _ v₀ w₀ with m|m|m
    · obtain ⟨j,l⟩ := scale₁.onto v (scale₀.bound p).2.1
        (scale₁.ord.1 _ (scale₁.bound q).2.2 _ m)
      have r := (scale₁.less l q).mp m
      obtain ⟨_,k⟩ := scale₀.total j (by
        exact oa.1 _ (scale₀.bound p).1 _ r)
      exact (SetTree.irrefl _ (ih j r _ _ k l ▸ (scale₀.less k p).mpr r)).elim
    · exact m
    obtain ⟨j,l⟩ := scale₀.onto w (scale₁.bound q).2.1
      (scale₀.ord.1 _ (scale₀.bound p).2.2 _ m)
    have r := (scale₀.less l p).mp m
    obtain ⟨_,k⟩ := scale₁.total j (ob.1 _ (scale₁.bound q).1 _ r)
    exact (SetTree.irrefl _ ((ih j r _ _ l k).symm ▸ (scale₁.less k q).mpr r)).elim
  exact t _ _ p q

theorem scale_next (l : Register.Later a b) (o : IsOrd b) : Register.Later d e := by
  obtain ⟨v,h⟩ := scale₁.total a l.1
  obtain ⟨_,x,t⟩ := scale₁.bound h
  have eq : d = v := by
    rcases SetTree.Build.compare _ _ scale₀.ord (member_ord scale₁.ord t) with q|q|q
    · obtain ⟨i,y⟩ := scale₁.onto d scale₀.start (scale₁.ord.1 _ t _ q)
      obtain ⟨_,p⟩ := scale₀.total i ((scale₁.less y h).mp q)
      have z := agree_scales s scale₀ scale₁ (member_ord o l.1) o p y
      exact (SetTree.irrefl _ (z ▸ (scale₀.bound p).2.2)).elim
    · exact q
    obtain ⟨i,y⟩ := scale₀.onto v x q
    have u := (scale₀.bound y).1
    obtain ⟨_,p⟩ := scale₁.total i (o.1 _ l.1 _ u)
    have z := agree_scales s scale₀ scale₁ (member_ord o l.1) o y p
    exact (SetTree.irrefl _ (z ▸ (scale₁.less p h).mpr u)).elim
  subst v
  refine ⟨t,?_⟩
  intro i m
  rcases SetTree.Build.compare _ _ (member_ord scale₁.ord m) (x.ord scale₀.ord)
    with n|n
  · exact .inl (x.down scale₀.ord n)
  obtain ⟨j,y⟩ := scale₁.onto _ (n.symm.imp id Eq.symm) m
  rcases l.2 _ (scale₁.bound y).1 with p|rfl
  · exact .inl ((scale₁.less y h).mpr p)
  exact .inr (scale₁.single y h)

#print axioms scale_next
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
