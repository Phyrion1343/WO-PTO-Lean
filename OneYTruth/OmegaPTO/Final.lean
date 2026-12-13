import OneYTruth.OmegaPTO.ReflectionExact
import OneYTruth.OmegaPTO.ZeroNativeRank

/-!
# From positive-arity sentinel simulations to the two exact comparisons

The parameter K counts key entries, so the seed is [1,K+3]. The theory
is an external scheme over the positive finite band counts. The second
WO convention adds proof obligations for totality and strict linearity.
The K=0 simulation is independent of all positive-arity simulations.
-/
namespace OmegaY.PTO.Final
open Expansion.Dynamics Ordinal OneY.PairPTO OneY.PairPTO.Calibration
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second

theorem bottom : b 1 = seedRank 2 :=
  Zero.Native.exact_scale.symm.trans Zero.exact_scale

theorem bottom_exact :
    woPTO aca₀ (theoryAt 0) = b 1 ∧ woPTO strongBase (theoryAt 0) = b 1 :=
  ⟨(reflection_exact 0).1.trans Zero.Native.exact_scale,
    (reflection_exact 0).2.trans Zero.Native.exact_scale⟩

variable (h : ∀ K r : Nat, 0 < K → Seven K r)
include h

theorem scale_eq (K : Nat) : scale K = b (K+1) := by
  cases K with
  | zero => exact Zero.Native.exact_scale
  | succ k => exact Fair.scale_eq_of_seven _ (fun _ => h _ _ (Nat.succ_pos k))

theorem fair_lt (K r : Nat) : type (Fair.Lt K r) < b (K+1) := by
  cases K with
  | zero => exact Zero.Native.below r
  | succ k => exact (Fair.address (k+1) r).lt_seed (h _ _ (Nat.succ_pos k))

theorem fair_lub (K : Nat) :
    IsLUB (Set.range (fun r => type (Fair.Lt K r))) (b (K+1)) :=
  (scale_eq h K) ▸ Fair.fair_lub K

theorem fixed (K : Nat) :
    woPTO aca₀ (theoryAt K) = b (K+1) ∧ woPTO strongBase (theoryAt K) = b (K+1) :=
  ⟨(reflection_exact K).1.trans (scale_eq h _),(reflection_exact K).2.trans (scale_eq h _)⟩

theorem fixed_seed (D : Nat) (p : 0 < D) :
    b D = woPTO aca₀ (theoryAt (D-1)) ∧ b D = woPTO strongBase (theoryAt (D-1)) := by
  have e := fixed h (D-1)
  rw [Nat.sub_add_cancel p] at e
  exact ⟨e.1.symm,e.2.symm⟩

theorem descendants (D : Nat) (p : 0 < D) :
    ∃ i : IsWellOrder _ (Subrel Before (fun s => Desc s.val (seed D))),
      @type _ _ i = woPTO aca₀ (theoryAt (D-1)) ∧
      @type _ _ i = woPTO strongBase (theoryAt (D-1)) := by
  obtain ⟨i,e⟩ := strict_descendants D
  exact ⟨i,e.trans (fixed_seed h D p).1,e.trans (fixed_seed h D p).2⟩

theorem all : allScales = omegaType := by
  rw [omegaType_eq]
  exact congrArg iSup (funext (scale_eq h))

theorem union :
    woPTO aca₀ unionTheory = omegaType ∧ woPTO strongBase unionTheory = omegaType :=
  ⟨reflection_union.1.trans (all h),reflection_union.2.trans (all h)⟩

theorem supremum :
    omegaType = ⨆ K, woPTO aca₀ (theoryAt K) := by
  rw [omegaType_eq]
  exact congrArg iSup (funext fun k => (fixed h k).1.symm)

theorem strong_supremum :
    omegaType = ⨆ K, woPTO strongBase (theoryAt K) := by
  rw [omegaType_eq]
  exact congrArg iSup (funext fun k => (fixed h k).2.symm)

theorem orders (K : Nat) :
    woPTO aca₀ (orderTheory K) = b (K+1) ∧ woPTO strongBase (orderTheory K) = b (K+1) :=
  ⟨(exact_orders K).1.trans (scale_eq h _),(exact_orders K).2.trans (scale_eq h _)⟩

theorem orders_union :
    woPTO aca₀ (⋃ K, orderTheory K) = omegaType ∧
    woPTO strongBase (⋃ K, orderTheory K) = omegaType :=
  ⟨all_orders_exact.1.trans (all h),all_orders_exact.2.trans (all h)⟩

theorem jump (D : Nat) (p : 0 < D) : epsilonAbove (b D) < b (D+1) := by
  rw [(fixed_seed h D p).1,← (fixed h D).1]
  have e := reflection_jump (D-1)
  rw [Nat.sub_add_cancel p] at e
  exact e

theorem unary : b 2 = type OneY.Numeric.GeneratedLt :=
  (fixed h 1).1.symm.trans reflection_one

theorem union_strict {T : Presentation} (p : Proven aca₀ unionTheory T) :
    T.otp < omegaType :=
  (PTO.union_strict p).trans_eq (all h)

theorem fixed_strict (K : Nat) {T : Presentation} (p : Proven aca₀ (theoryAt (K+1)) T) :
    T.otp < b (K+2) :=
  (strict_theory p).trans_eq (scale_eq h (K+1))

end OmegaY.PTO.Final
#print axioms OmegaY.PTO.Final.bottom_exact
#print axioms OmegaY.PTO.Final.descendants
#print axioms OmegaY.PTO.Final.fixed
#print axioms OmegaY.PTO.Final.union
#print axioms OmegaY.PTO.Final.supremum
#print axioms OmegaY.PTO.Final.strong_supremum
#print axioms OmegaY.PTO.Final.orders_union
#print axioms OmegaY.PTO.Final.jump
#print axioms OmegaY.PTO.Final.unary
