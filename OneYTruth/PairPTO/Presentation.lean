import OneYTruth.PairPTO.PrimitiveIndex
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Presentations by an actual partial recursive code

WO is attached to the program, including its particular index. We use
the canonical pairing of the inputs and the output bits 0 and 1. Every
program admitted here has externally verified totality and gives an
actual well-order. Distinct programs may decide the same relation.
-/
namespace OneY.PairPTO.Calibration

open scoped Classical
open Nat.Partrec (Code)

structure Presentation where
  index : Code
  lt : Nat → Nat → Prop
  computes : ∀ x y, index.eval (Nat.pair x y) = Part.some (if lt x y then 1 else 0)
  wo : IsWellOrder Nat lt

namespace Presentation

noncomputable def otp (C : Presentation) : Ordinal.{0} := @Ordinal.type Nat C.lt C.wo

/-- Equality of program indices forces equality of presented relations. -/
theorem ext_lt {C D : Presentation} (e : C.index = D.index) : C.lt = D.lt := by
  funext x y
  have h := C.computes x y
  rw [e,D.computes] at h
  apply propext
  by_cases a : C.lt x y <;> by_cases b : D.lt x y <;> simp_all

theorem code_exists (L : Nat → Nat → Prop)
    (p : ComputablePred (fun z : Nat × Nat => L z.1 z.2)) :
    ∃ c : Code, ∀ x y, c.eval (Nat.pair x y) = Part.some (if L x y then 1 else 0) := by
  have pred : ComputablePred (fun z : Nat => L z.unpair.1 z.unpair.2) :=
    ⟨inferInstance, p.decide.comp Computable.unpair⟩
  have test : Computable (fun z : Nat => if L z.unpair.1 z.unpair.2 then 1 else (0 : Nat)) :=
    ComputablePred.ite (Computable.const 1) (Computable.const 0) pred
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp test)
  refine ⟨c,fun x y => ?_⟩
  rw [hc]
  simp

noncomputable def ofComputable (L : Nat → Nat → Prop)
    (p : ComputablePred (fun z : Nat × Nat => L z.1 z.2)) (w : IsWellOrder Nat L) :
    Presentation :=
  ⟨(code_exists L p).choose,L,(code_exists L p).choose_spec,w⟩

noncomputable def ofPrimrec (L : Nat → Nat → Prop) (p : PrimrecRel L)
    (w : IsWellOrder Nat L) : Presentation :=
  ofComputable L (PrimrecPred.computablePred p) w

def Uniform (L : Nat → Nat → Nat → Prop) : Prop :=
  PrimrecPred (fun z : Nat × Nat × Nat => L z.1 z.2.1 z.2.2)

theorem family_exists (L : Nat → Nat → Nat → Prop) (p : Uniform L) :
    ∃ c : Code, NoSearch c ∧ ∀ n x y, (c.curry n).eval (Nat.pair x y) =
      Part.some (if L n x y then 1 else 0) := by
  have test : PrimrecPred (fun z : Nat × Nat => L z.1 z.2.unpair.1 z.2.unpair.2) :=
    PrimrecPred.comp p (Primrec.fst.pair (Primrec.unpair.comp Primrec.snd))
  obtain ⟨c,h,hc⟩ := compile_test (test.comp Primrec.unpair)
  refine ⟨c,h,fun n x y => ?_⟩
  rw [Code.eval_curry,hc]
  simp

/-- Choose one program for all fragments, then specialize its first input.
This gives primitive recursive variation in the fragment number even
though the program for the uniform predicate is chosen existentially. -/
noncomputable def family (L : Nat → Nat → Nat → Prop) (p : Uniform L)
    (w : ∀ n, IsWellOrder Nat (L n)) (n : Nat) : Presentation :=
  ⟨(family_exists L p).choose.curry n,L n,(family_exists L p).choose_spec.2 n,w n⟩

theorem family_noSearch (L : Nat → Nat → Nat → Prop) (p : Uniform L)
    (w : ∀ n, IsWellOrder Nat (L n)) (n : Nat) :
    NoSearch (family L p w n).index :=
  (family_exists L p).choose_spec.1.curry n

theorem primrec_indices (L : Nat → Nat → Nat → Prop) (p : Uniform L)
    (w : ∀ n, IsWellOrder Nat (L n)) :
    Primrec fun n => (family L p w n).index :=
  Code.primrec₂_curry.comp (Primrec.const _) Primrec.id

end Presentation
end OneY.PairPTO.Calibration
