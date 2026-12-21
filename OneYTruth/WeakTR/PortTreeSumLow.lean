import OneYTruth.WeakTR.PortTreeSum

/-! Bounded induction and definability for the ordered sums. -/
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

theorem jump_low (p₀' : WRel op) (r₀' : WRel R₀) (i₀ : Shown B Γ p) (a₀ : Shown B Γ q) (b₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Jump op R₀ (p τ) (q τ) (l τ)) := by
  exact (Defined.or (Defined.and (by
        refine allObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact ((r₀' (i₀.comp (m1.ground B)) h1)).neg)
      (Defined.arithmetic s (a₀.eq b₀)))
    (by
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (r₀' (i₀.comp (m2.ground B)) h2)
        (p₀' h2 ((a₀.comp (m2.ground B)).pair (b₀.comp (m2.ground B)))))))

def TallyTest (op R₀ : Class₂ A) (d f : Obj A) :=
  lookup f (zero A) (zero A) ∧
    (∀ i a b, lookup f i a → lookup f i b → a = b) ∧
    ∀ i v, mem i d → mem v (omega A) → Register.Later i v →
      ∀ a, lookup f i a → ∃ b, lookup f v b ∧ Jump op R₀ i a b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem tally_iff : TallyTest op R₀ d f ↔ Tally op R₀ d f :=
  ⟨fun q => ⟨q.1,q.2.1,q.2.2⟩,fun q => ⟨q.first,q.unique,q.next⟩⟩

theorem tally_test_low (p₀' : WRel op) (r₀' : WRel R₀) (d₀ : Shown B Γ p) (f₀ : Shown B Γ q) :
    Defined B Γ (fun τ => TallyTest op R₀ (p τ) (q τ)) := by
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
                (jump_low s (op:=op) (R₀:=R₀) p₀' r₀' (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h6.comp (m7.ground B)) h7)))))))))))

theorem tally_low (u : WRel op) (v : WRel R₀) (d₀ : Shown B Γ p) (f₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Tally op R₀ (p τ) (q τ)) :=
  (tally_test_low s u v d₀ f₀).congr (fun _ => tally_iff)

theorem sum_low (u : WRel op) (v : WRel R₀) : WRel (Sum op R₀) := by
  intro X Γ d x a b
  refine exObj s ?_
  intro Y Δ π m y z
  exact (tally_low s u v (a.comp (m.ground B)) z).and
    (Defined.arithmetic s (z.entry (a.comp (m.ground B)) (b.comp (m.ground B))))

omit [Nonempty R] in
/-- Bounded induction on an internal finite ordinal, with the endpoint included. -/
theorem across (u : Wide S) (n : mem d (omega A)) (start : S (zero A))
    (step : ∀ i v, mem i d → mem v (omega A) → Register.Later i v → S i → S v) :
    S d := by
  let P j := Le j d → S j
  have w : Wide P := fun t => (le_def s t (.const _ d)).imp (u t)
  refine Wide.induct s (P:=P) w ?_ d (.inr rfl)
  intro j ih l
  have m := below_finite l n
  rcases at_zero (member_ord (omega_ord _) m) with rfl|h
  · exact start
  obtain ⟨i,p⟩ := precedes m h
  have t := l.down (member_ord (omega_ord _) n) p.1
  exact step _ _ t m p (ih _ p.1 (.inl t))

#print axioms across
#print axioms sum_low

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
