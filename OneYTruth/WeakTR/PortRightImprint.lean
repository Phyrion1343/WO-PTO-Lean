import OneYTruth.WeakTR.PortRightBasin

/-! Translate a whole basin uniformly. Parents below its left boundary remain external. -/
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
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
open Script Encodable Seed
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]
variable {m₀ n₀' j₀' i₀' : ℕ}
variable {S T U : ZeroY.Expr} {m i j a b c d e f y x z H K k n t v p q r : ℕ}

structure Imprint (S T : ZeroY.Expr) (x a b d : ℕ) (trn : ℕ → ℕ) : Prop where
  size : b+d ≤ T.values.length
  order : StrictMono trn
  shift : ∀ y, a ≤ y → trn y = y+d
  height : ∀ y, a ≤ y → y < b → ht T (trn y) = ht S y
  tip : ∀ y, a ≤ y → y < b → Seed.top T (trn y) = Seed.top S y
  rows : ∀ y, a ≤ y → y < b → ∀ r, par T r (trn y) = (par S r y).map trn
  start : trn x < a+d

variable {trn : ℕ → ℕ} (stamp : Imprint S T x a b d trn)
include stamp

theorem Imprint.basin (u : Basin S x a b) : Basin T (trn x) (a+d) (b+d) := by
  refine ⟨stamp.start,Nat.add_le_add_right u.2.1 d,stamp.size,?_⟩
  intro y l h
  have v : a ≤ y-d := by omega
  have w : y-d < b := by omega
  have e : trn (y-d) = y := (stamp.shift _ v).trans (by omega)
  rcases u.2.2.2 _ v w with ⟨g,t⟩|⟨z,p,t⟩
  · refine .inl ⟨⟨?_,?_⟩,?_⟩
    · exact e ▸ ((stamp.height _ v w).trans g.height)
    · exact e ▸ ((stamp.tip _ v w).trans g.tip)
    exact e ▸ ((stamp.rows _ v w 0).trans (by rw [t];rfl))
  exact .inr ⟨trn z,by rw [stamp.shift _ p];omega,e ▸ ((stamp.rows _ v w 0).trans (by rw [t];rfl))⟩

theorem Imprint.local_eq (o : Option ℕ) :
    localRef (a+d) (o.map trn) = localRef a o := by
  cases o with
  | none => rfl
  | some z =>
    rcases lt_or_ge z a with t|t
    · have e := (stamp.order t).trans_eq (stamp.shift _ le_rfl)
      simp [localRef,t,e]
    simp [localRef,stamp.shift _ t,t.not_gt,Nat.add_sub_add_right]

theorem Imprint.sign (l : a ≤ y) (u : y < b) :
    signatureAt T (a+d) (y+d) = signatureAt S a y := by
  rw [← stamp.shift _ l]
  refine Prod.ext (stamp.height _ l u) (Prod.ext (stamp.tip _ l u) ?_)
  funext i
  change localRef (a+d) (par T i (trn y)) = localRef a (par S i y)
  rw [stamp.rows _ l u,stamp.local_eq]

theorem Imprint.panel (p : Panel U S k n) (l : k+n = a) (r : U.values.length+n = b) :
    Panel U T k (n+d) := by
  subst a b
  refine ⟨p.base,by rw [← Nat.add_assoc];exact stamp.size,?_⟩
  intro y q t
  rw [← Nat.add_assoc,← Nat.add_assoc,stamp.sign (Nat.add_le_add_right q n)
    (Nat.add_lt_add_right t n),p.sign y q t]
#print axioms Imprint.panel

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
