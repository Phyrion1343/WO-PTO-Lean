import OneYTruth.WeakTR.PortRightPanel

/-! Bounded comparison of a normalized history against an interval in a real word. -/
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

variable {p₀' q₀ : (ℕ → ℕ) → ℕ} {p₁' q₁ : (ℕ → N) → N}

noncomputable def panelCode (m z w : ℕ) :=
  panelCheck m z.unpair.1 z.unpair.2 w.unpair.1 w.unpair.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem panelCode_pr (m : ℕ) : PrimrecRel (panelCode m) := by
  have t := Primrec.unpair.comp (Primrec.fst : Primrec (@Prod.fst ℕ ℕ))
  have u := Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd ℕ ℕ))
  exact panelCheck_pr m (Primrec.fst.comp t) (Primrec.snd.comp t)
    (Primrec.fst.comp u) (Primrec.snd.comp u)

noncomputable def panelIndex (m : ℕ) :=
  (standard_names (panelCode m) (PrimrecPred.computablePred (panelCode_pr m)).to_re).choose

def FitsPanel (A : Source.Numbers B) (m : ℕ) (i a x c : N) :=
  B.test (panelIndex m) (A.raw.pair i a) (A.raw.pair x c)

noncomputable def panelTerm (j : TermAt B f₀ g₀) (a : TermAt B k₀' l₀')
    (x : TermAt B p₀' p₁') (c : TermAt B q₀ q₁)
    (A : Source.Numbers B) (m : ℕ) :
    Claim B (fun σ => panelCheck m (f₀ σ) (k₀' σ) (p₀' σ) (q₀ σ))
      (fun σ => FitsPanel A m (g₀ σ) (l₀' σ) (p₁' σ) (q₁ σ)) := by
  have e : ACA.standard (panelIndex m) = panelCode m :=
    (standard_names _ (PrimrecPred.computablePred (panelCode_pr m)).to_re).choose_spec
  simpa only [e,panelCode,FitsPanel,Nat.unpair_pair] using
    (j.zip a A).rel (x.zip c A) (panelIndex m)



#print axioms panelTerm

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
