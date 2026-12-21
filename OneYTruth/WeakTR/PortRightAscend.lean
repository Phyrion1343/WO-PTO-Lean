import OneYTruth.WeakTR.PortRightPaid
import OneYTruth.WeakTR.CostCodes
import OneYTruth.WeakTR.SuffixUpper

/-! A numerical test for genuine ancestry at the height of a heated owner. -/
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
open Script Encodable
variable {f₀ k₀' : (ℕ → ℕ) → ℕ} {g₀ l₀' : (ℕ → N) → N}

def ascendCode (m i j : ℕ) :=
  reaches m i.unpair.1 i.unpair.2 j.unpair.1 j.unpair.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ascendCode_pr (m : ℕ) : PrimrecRel (ascendCode m) :=
  reaches_pr m (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))

noncomputable def ascendIndex (m : ℕ) :=
  (standard_names (ascendCode m) (PrimrecPred.computablePred (ascendCode_pr m)).to_re).choose
def Ascends (A : Source.Numbers B) (m : ℕ) (i r x y : N) :=
  B.test (ascendIndex m) (A.raw.pair i r) (A.raw.pair x y)

variable {p₀' q₀ : (ℕ → ℕ) → ℕ} {p₁' q₁ : (ℕ → N) → N}

noncomputable def ascendsTerm (j : TermAt B f₀ g₀) (r : TermAt B k₀' l₀')
    (x : TermAt B p₀' p₁') (y : TermAt B q₀ q₁) (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => reaches m (f₀ σ) (k₀' σ) (p₀' σ) (q₀ σ))
      (fun σ => Ascends A m (g₀ σ) (l₀' σ) (p₁' σ) (q₁ σ)) := by
  have c : ACA.standard (ascendIndex m) = ascendCode m :=
    (standard_names _ (PrimrecPred.computablePred (ascendCode_pr m)).to_re).choose_spec
  simpa only [c,ascendCode,Ascends,Nat.unpair_pair] using (j.zip r A).rel (x.zip y A) (ascendIndex m)

#print axioms ascendsTerm
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
