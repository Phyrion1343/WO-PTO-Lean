import OneYTruth.WeakTR.PortRightWithStem

/-! Realize every length at least four of the initial work word, with the exact stem leg. -/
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

open Numeric PairPTO PairPTO.Native
section
omit s [Nonempty R] [Nonempty O]
variable (A : Numbers B)
set_option maxHeartbeats 3600000
theorem take_stem (m : ℕ) (i x : N)
    (l : Le (slot A 4) (num A x)) (v : Le (num A x) (width ht₀ A m i))
    (b : GroundBase (ht₀:=ht₀) A m i) :
    ∃ p, width ht₀ A m p = num A x ∧ FitsPanel A m p i (digit A 3) A.raw.zero ∧
      GroundBase (ht₀:=ht₀) A m p := by
  obtain ⟨⟨_,e,h,z⟩,g⟩ := b
  obtain rfl := SetTree.injective A e
  suffices ∃ p, (widthNo ht₀ m).app p = x ∧ FitsPanel A m p i (digit A 3) A.raw.zero ∧
      (heightNo ht₀ m).eval A p (digit A 3) = digit A 1 ∧
      (topNo ht₀ m).eval A p (digit A 3) = digit A 1 ∧
      Parent A m p A.raw.zero (digit A 3) A.raw.zero by
    obtain ⟨_,a,k,w,t,r⟩ := this
    exact ⟨_,congrArg (num A) a,k,⟨_,rfl,congrArg _ w,congrArg _ t⟩,(leg_num _ _ _ _ _ _).mpr r⟩
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let test₀ := ((V1.lt (constAt A 4)).not.imp (((V0.use (widthNo ht₀ m)).lt V1).not.imp (((V0.call (constAt A 3) (heightNo ht₀ m) A).eq (constAt A 1)).imp (((V0.call (constAt A 3) (topNo ht₀ m) A).eq (constAt A 1)).imp ((V0.parent (nullAt A) (constAt A 3) (nullAt A) A m).imp ((((V2.use (widthNo ht₀ m)).eq V1).and ((panelTerm V2 V0 (constAt A 3) (nullAt A) A m).and (((V2.call (constAt A 3) (heightNo ht₀ m) A).eq (constAt A 1)).and (((V2.call (constAt A 3) (topNo ht₀ m) A).eq (constAt A 1)).and (V2.parent (nullAt A) (constAt A 3) (nullAt A) A m))))).ex 2))))))
  let τ (n : ℕ) := if n = 0 then i else if n = 1 then x else A.raw.zero
  refine test₀.send ht₀ ?_ τ ((le_num _ _ _).mp l) ((le_num _ _ _).mp v) (SetTree.injective A h) (SetTree.injective A z) ((leg_num _ _ _ _ _ _).mp g)
  intro σ a b r t p
  change ¬ (σ 1) < 4 at a
  change ¬ Script.width m (σ 0) < (σ 1) at b
  change Script.atHeight m (σ 0) 3 = 1 at r
  change Script.atTop m (σ 0) 3 = 1 at t
  change Script.atPar m (σ 0) 0 3 = some 0 at p
  change ∃ z, Script.width m z = (σ 1) ∧ panelCheck m z (σ 0) 3 0 ∧
    Script.atHeight m z 3 = 1 ∧ Script.atTop m z 3 = 1 ∧ Script.atPar m z 0 3 = some 0
  obtain ⟨_,w,y,k,f,q⟩ := native_stem (not_lt.mp a) (not_lt.mp b)
  exact ⟨_,w,y,k.trans r,f.trans t,q.trans p⟩
#print axioms take_stem
end


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
