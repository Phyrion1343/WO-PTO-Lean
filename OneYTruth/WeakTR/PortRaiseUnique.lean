import OneYTruth.WeakTR.PortHeatWord

/-! A change in the upper endpoint does not change the common heated positions. -/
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

variable (heat₀ : Heating c d u g t a b w) (heat₁ : Heating c d' u g' t₀ a' b' w')
include heat₀ heat₁

theorem Heating.index_eq (p : lookup g x i) (q : lookup g' x j) : i = j := by
  let P (x : Obj A) := ∀ i j, lookup g x i → lookup g' x j → i = j
  have low : Wide P := by
    intro X Γ z x₀
    exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((Expr.const _ g).entry (x₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B))))
      (Defined.imp (Defined.arithmetic s ((Expr.const _ g').entry (x₀.comp ((m1.trans m2).ground B)) h2))
      (Defined.arithmetic s ((h1.comp (m2.ground B)).eq h2)))))
  have l : P x := by
    refine Wide.induct s (P:=P) low ?_ x
    intro x ih i j p q
    apply SetTree.ext
    intro z
    rw [heat₀.index.predecessors _ _ p,heat₁.index.predecessors _ _ q]
    constructor
    · rintro ⟨y,h,v,r⟩
      have m := ((heat₁.source _).mp (heat₁.index.domain.domain q)).2.down heat₁.ord v
      have t := (heat₁.source y).mpr ⟨((heat₀.source _).mp h).1,.inl m⟩
      obtain ⟨_,u,_⟩ := heat₁.index.at_point t
      obtain rfl := ih y v _ _ r u
      exact ⟨_,t,v,u⟩
    rintro ⟨y,h,v,r⟩
    have m := ((heat₀.source _).mp (heat₀.index.domain.domain p)).2.down heat₀.ord v
    have t := (heat₀.source y).mpr ⟨((heat₁.source _).mp h).1,.inl m⟩
    obtain ⟨_,u,_⟩ := heat₀.index.at_point t
    obtain rfl := ih y v _ _ u r
    exact ⟨_,t,v,u⟩
  exact l _ _ p q

theorem Heating.agree (p : Raise c g t x y) (q : Raise c g' t₀ x z) : y = z := by
  rcases p with ⟨m,rfl⟩|⟨i,v,l⟩
  · exact heat₁.single (.inl ⟨m,rfl⟩) q
  rcases q with ⟨m,rfl⟩|⟨j,v',l'⟩
  · exact (heat₀.gap m v).elim
  obtain rfl := Heating.index_eq s heat₀ heat₁ v v'
  exact agree_scales s heat₀.scale heat₁.scale (heat₀.index.ordinal heat₀.order)
    (heat₁.index.ordinal heat₁.order) l l'

omit heat₀ heat₁ in
theorem HeatWord.unique (o : IsOrd k) (p : HeatWord c h k f y) (q : HeatWord c h k f z) :
    y = z := by
  obtain ⟨_,_,g,t₁,_,_,_,v,l,h₀,t⟩ := p
  obtain ⟨_,_,g',t₂,_,_,_,v',l',h₁,t'⟩ := q
  obtain rfl := word_length v v'
  obtain rfl := l.unique s o l'
  have a := (heating_iff s).mp h₀
  have b := (heating_iff s).mp h₁
  have eq : Raise c g t₁ = Raise c g' t₂ := by
    funext i j
    apply propext
    have aux {i j g t₁ a b d w g' t₂ a' b' w' u : Obj A}
        (m : Heating c d u g t₁ a b w) (n : Heating c d u g' t₂ a' b' w')
        (p : Raise c g t₁ i j) : Raise c g' t₂ i j := by
      rcases p with l|⟨k,p,q⟩
      · exact .inl l
      obtain ⟨x,y⟩ := (m.source _).mp (m.index.domain.domain p)
      obtain ⟨_,_,v,t⟩ := n.full x y
      have e := Heating.agree s m n (.inr ⟨_,p,q⟩) (.inr ⟨_,v,t⟩)
      exact .inr ⟨_,v,e.symm ▸ t⟩
    exact ⟨aux a b,aux b a⟩
  rw [eq] at t
  exact moved_unique t t'

#print axioms Heating.agree
#print axioms HeatWord.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
