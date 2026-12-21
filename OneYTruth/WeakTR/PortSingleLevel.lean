import OneYTruth.WeakTR.PortSingleProfile

/-! For the replicated first edge, order comparisons with a cut are exact even at position one. -/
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

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Level.one : Level (tag₁ A) (tag₁ A) :=
  ⟨z_one _,.inr ⟨rfl,rfl⟩⟩

theorem Level.unique (p : Level i j) (q : Level r j) (o : IsOrd j) : i = r := by
  rcases p with ⟨hi,p|⟨rfl,rfl⟩⟩ <;> rcases q with ⟨hr,q|⟨rfl,e⟩⟩
  · exact Le.same (q.2 _ p.1) (p.2 _ q.1) (member_ord o q.1)
  · subst j
    exact (opposite (member_ord o p.1) (first_le (member_ord o p.1) hi) p.1).elim
  · exact (opposite (member_ord o q.1) (first_le (member_ord o q.1) hr) q.1).elim
  · rfl

theorem Level.inside (p : Level i j) (_o : IsOrd j) : Le i j := by
  rcases p.2 with q|⟨rfl,rfl⟩
  · exact .inl q.1
  exact .inr rfl

theorem Level.lift (p : mem (zero A) i) (l : Register.Later i j) : Level i j :=
  ⟨p,.inl l⟩

theorem Boundary.level (q : Boundary a b) (o : IsOrd a) : Level a b := by
  rcases q with ⟨rfl,rfl⟩|⟨p,l⟩
  · exact .one
  exact .lift (o.1 _ p _ (z_one _)) l

theorem Boundary.test (q : Boundary a b) (p : Level i j) (o : IsOrd b) (r : IsOrd j) :
    Le b j ↔ Le a i := by
  rcases q with ⟨rfl,rfl⟩|⟨w,q⟩
  · have z := first_le ((p.inside r).ord r) p.1
    exact iff_of_true (z.chain (p.inside r) r) z
  rcases p.2 with h|⟨rfl,rfl⟩
  · exact later_le q h o r
  exact iff_of_false (fun e => opposite r e (o.1 _ q.1 _ w))
    (fun e => opposite r e w)

theorem Boundary.below (q : Boundary a b) (p : Level i j) (o : IsOrd b) (r : IsOrd j)
    (t : mem j b) : mem i a :=
  ((SetTree.Build.compare _ _ ((p.inside r).ord r)
    (((q.level (by rcases q with ⟨rfl,rfl⟩|⟨_,q⟩;exact o;exact member_ord o q.1)).inside o).ord o))).resolve_right
      (fun l => opposite r ((q.test p o r).mpr (l.symm.imp_right Eq.symm)) t)

end

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
