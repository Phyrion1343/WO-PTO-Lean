import OneYTruth.WeakTR.PortRightLater

/-! The first gate separates earlier siblings. Every column up to the end of the string lies below the host. -/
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
include ht₀ in
theorem gate_span (m : ℕ) (ι x a b y : N) (p : HasBasin A m ι x a b)
    (l : B.test lessIndex a b) (r : B.test lessIndex x y) (v : B.test lessIndex y b) :
    Ascends A m ι A.raw.zero x y := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let test₀ := ((basinTerm V0 V1 V2 V3 A m).imp ((V2.lt V3).imp ((V1.lt V4).imp ((V4.lt V3).imp (ascendsTerm V0 (nullAt A) V1 V4 A m)))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then x else if n = 2 then a else if n = 3 then b else y
  refine test₀.send ht₀ ?_ τ p l r v
  intro σ h l r v
  have g := whole_iff.mp h
  change (σ 4) < (σ 3) at v
  change (σ 1) < (σ 4) at r
  change (σ 2) < (σ 3) at l
  apply (Script.reaches_iff (v.trans_le g.2.2.1)).mpr
  rcases lt_or_ge (σ 4) (σ 2) with k|k
  · obtain ⟨z,d,_,a,t⟩ := g.cover le_rfl l
    exact Seed.between (.direct a) r (k.trans_le d)
  obtain ⟨z,_,_,a,t⟩ := g.cover k v
  rcases t with t|t
  · exact t ▸ (show Seed.anc _ 0 _ z from .direct a)
  exact (show Seed.anc _ 0 _ z from .direct a).trans t

theorem gate_fence (m : ℕ) (ι x a b y z : N) (p : HasBasin A m ι x a b)
    (l : B.test lessIndex a b) (r : B.test lessIndex x y) (v : B.test lessIndex y a)
    (u : B.test lessIndex z ((widthNo ht₀ m).app ι)) (h : Ascends A m ι A.raw.zero y z) :
    B.test lessIndex z a := by
  let V0 := variableAt B 0
  let V1 := variableAt B 1
  let V2 := variableAt B 2
  let V3 := variableAt B 3
  let V4 := variableAt B 4
  let V5 := variableAt B 5
  let test₀ := ((basinTerm V0 V1 V2 V3 A m).imp ((V2.lt V3).imp ((V1.lt V4).imp ((V4.lt V2).imp ((V5.lt (V0.use (widthNo ht₀ m))).imp ((ascendsTerm V0 (nullAt A) V4 V5 A m).imp (V5.lt V2)))))))
  let τ (n : ℕ) := if n = 0 then ι else if n = 1 then x else if n = 2 then a else if n = 3 then b else if n = 4 then y else z
  refine test₀.send ht₀ ?_ τ p l r v u h
  intro σ h l r v u k
  have g := whole_iff.mp h
  change (σ 5) < Script.width m (σ 0) at u
  have k := (Script.reaches_iff u).mp k
  change (σ 2) < (σ 3) at l
  change (σ 5) < (σ 2)
  rcases g.2.2.2 _ le_rfl l with ⟨_,d⟩|⟨j,q,d⟩
  · by_contra! w
    refine Seed.no_through d r ?_
    rcases w.eq_or_lt with c|c
    · rw [← c] at k;exact k
    exact Seed.between k v c
  exact (q.not_gt (show Seed.anc _ 0 _ _ from .direct d).lt).elim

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
