import OneYTruth.WeakTR.HotTails
import OneYTruth.WeakTR.FullUpper

/-! Reduction of the lower bound to recurrence of nonempty extraction payments on actual real-coded history paths. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

namespace Rows

open Script.Internal
variable (H₀ : ModelOf numberTruth B.test B.sets)
variable {n₁ n₂ n₃ n₄ : X → N} {m : ℕ}
set_option maxHeartbeats 1400000

open Play
def OftenHot (A : Numbers B) (h : ModelOf numberTruth B.test B.sets) (m : ℕ) (L : N → N) :=
  ∀ t, ∃ i x c, From A t i ∧ (widthNo h m).app (L i) = A.raw.S x ∧
    (widthNo h m).app (L (A.raw.S i)) ≠ x ∧ Pays A m (L i) (atNum A 1) A.raw.zero c

def HotPath (A : Numbers B) (h : ModelOf numberTruth B.test B.sets) (m : ℕ) (L : N → N) :=
  Indexed (fun i => num A (L i)) ∧ L A.raw.zero = A.raw.zero ∧
    (∀ i, B.test (stepIndex m) (L i) (L (A.raw.S i))) ∧ OftenHot A h m L

theorem of_path {f : N → N} (p : Script.Path B A m f) : ∃ L, HotPath A H₀ m L := by
  obtain ⟨L,d,z,a,t⟩ := hot_recurs s H₀ p
  refine ⟨L,d,z,fun i => (a i).1,fun u => ?_⟩
  obtain ⟨i,x,l,k,g,c,_,v,_⟩ := t u
  exact ⟨i,x,c,l,k,g,v⟩

def NoHot (m : ℕ) :=
  ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O]
    (B : Source.Structure N R O) (_ : Source.Model true B)
    (h : ModelOf numberTruth B.test B.sets) (A : Source.Numbers B) (L : N → N), ¬HotPath A h m L

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem noHot_stops (g : NoHot m) : Script.Stops m := by
  intro N R O _ _ _ B s h A f p
  obtain ⟨L,r⟩ := of_path s h p
  exact g B s h A L r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem exact_of_noHot (g : ∀ m, NoHot m) :
    Source.pto true = rho point ∧ Source.pto false = rho point := by
  have e := le_antisymm full_upper (Script.bound (fun m => noHot_stops (g m)))
  exact ⟨e,Source.same_pto.symm.trans e⟩

#print axioms exact_of_noHot

end Rows
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
