import OneYTruth.WeakTR.PortTreeReplace

/-! An order-preserving correspondence between two lists of children. -/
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

/-- Only actual children are matched. Positions outside the child list
can be present on either side without contributing a summand. -/
structure Matches (D R₀ R₁ : Class₂ A) (d e : Obj A) : Prop where
  low : WRel D
  ends : ∀ {i v}, D i v → mem i d ∧ mem v e
  lt : ∀ {i j v w}, D i v → D j w → (mem i j ↔ mem v w)
  left : ∀ {i j}, mem i d → R₀ i j → ∃ v, D i v
  right : ∀ {v j}, mem v e → R₁ v j → ∃ i, D i v
  eq : ∀ {i v j}, D i v → (R₀ i j ↔ R₁ v j)

def Matches.Cut (D R₀ : Class₂ A) (i v : Obj A) :=
  ∀ j w z, D j w → R₀ j z → (mem j i ↔ mem w v)

variable (match₀ : Matches D R₀ R₁ d e)
include match₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Matches.begin (k : Cut D R₀ (zero A) v) (n : mem j e)
    (l : mem j v) (r : R₁ j z) : False := by
  obtain ⟨_,h⟩ := match₀.right n r
  exact SetTree.zero _ _ ((k _ _ _ h (match₀.eq h |>.mpr r)).mpr l)

omit match₀ in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Matches.previous (ord : IsOrd j) (k : Cut D R₀ j v) (p : Register.Later i j)
    (none : ∀ z, ¬R₀ i z) : Cut D R₀ i v := by
  intro x y z a r
  rw [← k _ _ _ a r]
  constructor
  · exact fun l => ord.1 _ p.1 _ l
  intro l
  exact (p.2 _ l).resolve_right (by rintro rfl; exact none _ r)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Matches.at_point (t : D i v) : Cut D R₀ i v :=
  fun _ _ _ a _ => match₀.lt a t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Matches.next_empty (o : IsOrd d) (t : D i v) (h : Register.Later i j)
    (k : Cut D R₀ j w) (m : mem v' e) (l : mem v' w) (p : mem v v') (r : R₁ v' z) :
    False := by
  obtain ⟨i',q⟩ := match₀.right m r
  have y := (k _ _ _ q ((match₀.eq q).mpr r)).mpr l
  have u := (match₀.lt t q).mpr p
  rcases h.2 _ y with b|b
  · exact opposite (member_ord o (match₀.ends q).1) (.inl u) b
  exact SetTree.irrefl _ (b ▸ u)

omit match₀ in
theorem matchedCut_low (p₀' : WRel D) (r₀' : WRel R₀)
    (i₀ : Shown B Γ p) (v₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Matches.Cut D R₀ (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (p₀' (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
      (Defined.imp (r₀' (h1.comp ((m2.trans m3).ground B)) h3)
      (Defined.iff (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).mem (i₀.comp ((m1.trans (m2.trans m3)).ground B))))
        (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (v₀.comp ((m1.trans (m2.trans m3)).ground B))))))))

#print axioms Matches.next_empty

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
