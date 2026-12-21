import OneYTruth.WeakTR.PortRightZeroth

/-! The copied interval table uses genuine tiles for the host, and untruncated relocation for both endpoints. -/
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

def Sent (M : ℕ) (ι : N) (J : Class₂ A) (g y' z : Obj A) :=
  ∃ k y a e a' e', Image g k y y' ∧ Filed J y a e ∧
    CopyTo ht₀ M ι k a a' ∧ CopyTo ht₀ M ι k e e' ∧ z = pair a' e'

theorem sent_low (M : ℕ) (ι : N) (v : WRel J) (g : Obj A) :
    WRel (Sent ht₀ M ι J g) := by
  intro X Γ p q p₀ q₀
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
    exact (Defined.and (Defined.arithmetic s ((Expr.const _ g).entry ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)).pair (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B))) (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B))))
      (Defined.and (v (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair (h4.comp ((m5.trans m6).ground B))))
      (Defined.and (copy_def s ht₀ M ι (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h5.comp (m6.ground B)))
      (Defined.and (copy_def s ht₀ M ι (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h4.comp ((m5.trans m6).ground B)) h6)
      (Defined.arithmetic s ((q₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h5.comp (m6.ground B)).pair h6))))))))

variable {ht₀ : ModelOf numberTruth B.test B.sets}

omit s [Nonempty R] [Nonempty O] in
theorem sent_single (r : Single J) (lg : AddressMap x u c b g e h) :
    Single (Sent ht₀ M ι₀ J g) := by
  rintro i z z' ⟨_,_,_,_,_,_,t,q,l,v,rfl⟩ ⟨_,_,_,_,_,_,t',q',l',v',rfl⟩
  obtain ⟨rfl,rfl⟩ := pair_split (lg.pos.injective lg.order t t')
  obtain ⟨rfl,rfl⟩ := pair_split (r q q')
  obtain rfl := copy_single ht₀ _ _ _ l l'
  obtain rfl := copy_single ht₀ _ _ _ v v'
  rfl

omit s [Nonempty R] [Nonempty O] in
theorem CopyTo.first (p : CopyTo ht₀ M ι₀ (zero A) y z) : z = y := by
  obtain ⟨_,_,e,rfl,rfl⟩ := p
  obtain rfl := SetTree.injective A e
  exact congrArg _ (shift_zero ht₀ A _ _ _)

#print axioms sent_low

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
