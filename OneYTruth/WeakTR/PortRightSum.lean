import OneYTruth.WeakTR.PortRightAdd

/-! The addition graph matches ordinal addition even for nonstandard finite indices. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

open Local.Diagram.Static.Rows
def AddAt (a k v : Obj A) :=
  ∃ i j, num A i = a ∧ num A j = k ∧ num A ((addNo ht₀).eval A i j) = v

theorem add_low (p₀ : Shown B Γ p) (q₀ : Shown B Γ q) (l₀ : Shown B Γ l) :
    Defined B Γ (fun z => AddAt ht₀ (p z) (q z) (l z)) := by
  refine Defined.exN ?_
  intro Y Δ π h a x
  refine Defined.exN ?_
  intro Z Θ ρ k b y
  let t := (h.trans k).ground B
  refine (Defined.arithmetic s ((Expr.num A (k.num x)).eq (p₀.comp t))).and
    ((Defined.arithmetic s ((Expr.num A y).eq (q₀.comp t))).and ?_)
  have r : Known B Θ (fun z => (addNo ht₀).eval A (a (ρ z)) (b z)) :=
    Known.apply (Known.pair A (plain s (k.num x)) (plain s y)) (addNo ht₀).value
  refine r.use (P:=fun z j => num A j = l (π (ρ z))) ?_
  intro X1 C1 π1 v1 m1 h1
  exact Defined.arithmetic s ((Expr.num A h1).eq ((l₀.comp t).comp (m1.ground B)))

theorem add_plus (A : Numbers B) (a k : N) :
    Plus (num A a) (num A k) (num A ((addNo ht₀).eval A a k)) := by
  let P (k : Obj A) := ∀ v, AddAt ht₀ (num A a) k v → Plus (num A a) k v
  have low : Wide P := by
    intro X Γ p q
    refine allObj s ?_
    intro Y Δ π h b t
    let z := q.comp (h.ground B)
    exact (add_low s ht₀ (.const _ _) z t).imp (plus_low s (.const _ _) z t)
  have g : P (num A k) := by
    refine Wide.induct s (P:=P) low ?_ _
    rintro _ ih _ ⟨_,j,e,rfl,rfl⟩
    obtain rfl := (SetTree.injective A e).symm
    rcases at_zero (numeral_ord A j) with d|n
    · obtain rfl : A.raw.zero = j := SetTree.injective A d
      rw [add_start]
      exact sum_zero s (numeral_ord _ _)
    obtain ⟨i,t⟩ := precedes (full A j) n
    obtain ⟨b,rfl⟩ := (numbers _ _).mp ((omega_ord _).1 _ (full _ _) _ t.1)
    have r := ih _ t.1 _ ⟨a,b,rfl,rfl,rfl⟩
    obtain ⟨_,z⟩ := plus s (numeral_ord A a) (numeral_ord A j)
    have l := r.next s z t (numeral_ord _ _)
    rw [succ_eq t,add_next]
    have d : Register.Later (num A ((addNo ht₀).eval A a b))
        (num A (A.raw.S ((addNo ht₀).eval A a b))) :=
      ⟨(SetTree.successor _ _ _).mpr (.inr rfl),fun _ => (SetTree.successor _ _ _).mp⟩
    rw [later_same d l (numeral_ord _ _) z.ord,← succ_eq t]
    exact z
  exact g _ ⟨a,k,rfl,rfl,rfl⟩

#print axioms add_plus

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
