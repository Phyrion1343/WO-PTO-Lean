import OneYTruth.WeakTR.PortPacketReserve

/-! Finite strict linear orders in the original model have minima. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

def HasFirst (J : Class₂ A) (x : Obj A) :=
  (∀ i, ¬mem i x) ∨ ∃ i, mem i x ∧ ∀ j, mem j x → ¬ J j i

theorem hasFirst_def (h : WRel J) (x₀ : Shown B Γ p) :
    Defined B Γ (fun τ => HasFirst J (p τ)) := by
  exact (Defined.or (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact ((Defined.arithmetic s (h1.mem (x₀.comp (m1.ground B))))).neg)
    (by
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (Defined.arithmetic s (h2.mem (x₀.comp (m2.ground B))))
        (by
          refine allObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (Defined.imp (Defined.arithmetic s (h3.mem (x₀.comp ((m2.trans m3).ground B))))
            ((h h3 (h2.comp (m3.ground B)))).neg)))))


theorem ordered_finite (w : WRel J) (fin : IsFinite d)
    (irr : ∀ i, mem i d → ¬J i i)
    (cmp : ∀ i j, mem i d → mem j d → J i j ∨ i = j ∨ J j i)
    (tr : ∀ i j k, mem i d → mem j d → mem k d → J i j → J j k → J i k) :
    Ordered d J := by
  refine ⟨w,irr,cmp,tr,?_⟩
  rintro a sub ⟨u,m⟩
  let P (x : Obj A) := (∀ i, mem i x → mem i d) → HasFirst J x
  have wide : Wide P := by
    intro X Γ x x₀
    refine Defined.imp ?_ (hasFirst_def s (J:=J) w x₀)
    refine allObj s ?_
    intro Y Δ π r i i₀
    exact Defined.arithmetic s ((i₀.mem (x₀.comp (r.ground B))).imp (i₀.mem (.const _ d)))
  have q : P a := by
    refine SmallSet.induct s (S:=P) wide (fun _ => .inl (SetTree.zero A)) ?_
      (SmallSet.sub s fin sub)
    intro y z v ih add t
    have l : mem z v := (add _).mpr (.inr rfl)
    have n := t _ l
    have b : ∀ i, mem i y → mem i v := fun _ h => (add _).mpr (.inl h)
    rcases ih (fun _ h => t _ (b _ h)) with emp|⟨i,h,k⟩
    · refine .inr ⟨z,l,?_⟩
      intro j r
      rcases (add _).mp r with p|rfl
      · exact (emp _ p).elim
      exact irr _ n
    have r := t _ (b _ h)
    by_cases e : J z i
    · refine .inr ⟨z,l,?_⟩
      intro j a₀
      rcases (add _).mp a₀ with p|rfl
      · exact fun g => k _ p (tr _ _ _ (t _ a₀) n r g e)
      exact irr _ n
    refine .inr ⟨i,b _ h,?_⟩
    intro j a₀
    rcases (add _).mp a₀ with p|rfl
    · exact k _ p
    exact e
  exact (q sub).resolve_left (fun p => p _ m)

#print axioms ordered_finite

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
