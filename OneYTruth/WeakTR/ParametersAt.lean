import OneYTruth.WeakTR.LocalAgreement

/-! Parameters for reflection are finite constructions over earlier ordinals. Their closure is taken inside the number model. -/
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

def Includes (i a : Obj A) := ∀ x, mem x i → mem x a

def Param (i p : Obj A) :=
  ∀ b, SetTree.Closed b → Includes i b → mem p b

theorem includes_def (u : Shown B Γ p) (v : Shown B Γ q) :
    Defined B Γ (fun k => Includes (p k) (q k)) := by
  refine allObj s ?_
  intro Y Δ π m x b
  let l := m.ground B
  exact (Defined.arithmetic s (b.mem (u.comp l))).imp (Defined.arithmetic s (b.mem (v.comp l)))

theorem param_def : WRel (Param (A:=A)) := by
  intro X Γ p q u v
  refine allObj s ?_
  intro Y Δ π m y b
  let l := m.ground B
  exact (closed_def s b).imp ((includes_def s (u.comp l) b).imp
    (Defined.arithmetic s ((v.comp l).mem b)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Param.of_mem (u : mem x i) : Param i x := fun _ _ r => r _ u

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Param.pairing (u : Param i x) (v : Param i y) : Param i (pair x y) :=
  fun b c e => c.pair (u b c e) (v b c e)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Param.mono (m : Includes i j) (u : Param i x) : Param j x :=
  fun b c e => u b c (fun z p => e z (m z p))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Param.up (o : IsOrd j) (m : mem i j) (u : Param i x) : Param j x :=
  u.mono (fun _ p => o.1 _ m _ p)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Param.zero (i : Obj A) : Param i (num A A.raw.zero) :=
  fun _ b _ => b.empty

/-- The requests may mention the interior graph at arbitrary prices,
but they can inspect the current endpoint only at strictly lower prices. -/
def SameAt (J K : Class₂ A) (q d : Obj A) :=
  ∀ a, mem a q → ∀ z, (mem z d ∨ z = d) → (J a z ↔ K a z)

def Interior (J K : Class₂ A) (d : Obj A) :=
  ∀ a, (mem a d ∨ a = d) → ∀ z, J a z ↔ K a z

abbrev Query (A : Numbers B) := Class₂ A → Class₂ A → Obj A → Class₂ A

structure Language (A : Numbers B) where
  check : Query A
  localize : ∀ {J K L M : Class₂ A} {q p w : Obj A}, IsOrd w →
    Interior J K w → SameAt L M q w → (check J L q p w ↔ check K M q p w)
  low : ∀ {X : Type} {Γ : Ctx N R O X} {J K : X → Class₂ A} {p q w : X → Obj A},
    Family B Γ J → Family B Γ K → Shown B Γ q → Shown B Γ p → Shown B Γ w →
    Defined B Γ (fun u => check (J u) (K u) (q u) (p u) (w u))

#print axioms param_def
end Local
end Countable
end Inner

end OneY.WeakTR.Source
