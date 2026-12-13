import OneYTruth.PairPTO.Calibration
import OneYTruth.PairPTO.Exact

/-!
# Calibration for the geometric script orders

The program with external index n uses s = n+1 layers. Its order type
is seedRank (n+2), the rank of the 1-Y word (1,n+3).
Both the comparator and the map to program indices are primitive recursive.
As in Calibration, the derivability and single-WO inputs remain parameters.
-/
namespace OneY.PairPTO.Calibration

private theorem shift_uniform (L : Nat → Nat → Nat → Prop)
    (h : PrimrecPred (fun z : Nat × Nat × Nat => L z.1 z.2.1 z.2.2)) :
    Presentation.Uniform (fun n => L (n+1)) := by
  have project : Primrec (fun z : Nat × Nat × Nat => (z.1+1,z.2)) :=
    (Primrec.succ.comp Primrec.fst).pair Primrec.snd
  exact h.comp project

theorem geom_uniform : Presentation.Uniform (fun n => geomComparator (n+1)) :=
  shift_uniform geomComparator uniform_geomComparator

noncomputable def geom : Nat → Presentation :=
  Presentation.family (fun n => geomComparator (n+1)) geom_uniform
    (fun n => geomOrder (Nat.zero_lt_succ n))

theorem geom_indices : Primrec (fun n => (geom n).index) :=
  Presentation.primrec_indices (fun n => geomComparator (n+1)) geom_uniform
    (fun n => geomOrder (Nat.zero_lt_succ n))

theorem geom_otp (n : Nat) : (geom n).otp = seedRank (n+2) :=
  geom_exact (Nat.zero_lt_succ n)

theorem geom_cofinal : IsLUB (Set.range fun n => (geom n).otp) alpha := by
  simp_rw [geom_otp]
  exact alpha_lub 2

theorem geom_epsilon_le (n : Nat) :
    epsilonAbove (geom n).otp ≤ (geom (n+1)).otp := by
  rw [geom_otp,geom_otp]
  exact epsilonAbove_le (seedRank_strict (Nat.lt_succ_self _))
    (seed_fixed (Nat.zero_lt_succ _))

theorem geom_epsilon_lt (n : Nat) : epsilonAbove (geom n).otp < alpha :=
  lt_of_le_of_lt (geom_epsilon_le n) (by rw [geom_otp]; exact rho_lt_alpha _)

theorem geom_epsilon_lub :
    IsLUB (Set.range fun n => epsilonAbove (geom n).otp) alpha := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (geom_epsilon_lt n).le
  · intro b ub
    apply geom_cofinal.2
    rintro _ ⟨n,rfl⟩
    exact (epsilonAbove_lt _).le.trans (ub ⟨n,rfl⟩)

variable {S : Type} (K : Calculus S) (F : Nat → S)

/-- For just one added WO sentence there is no need for the downward
implication between fragments. -/
theorem geom_single (n : Nat)
    (one : IsLUB (spectrum K {K.wo (geom n).index}) (epsilonAbove (geom n).otp)) :
    IsLUB (spectrum K {K.wo (geom n).index}) (epsilonAbove (seedRank (n+2))) := by
  rw [← geom_otp n]
  exact one

/-- A single equivalent formulation only needs the two directions at n. -/
theorem geom_fragment (n : Nat)
    (forward : Derives K {F n} (K.wo (geom n).index))
    (backward : Derives K {K.wo (geom n).index} (F n))
    (one : IsLUB (spectrum K {K.wo (geom n).index}) (epsilonAbove (geom n).otp)) :
    IsLUB (spectrum K {F n}) (epsilonAbove (seedRank (n+2))) := by
  have eq : spectrum K {F n} = spectrum K {K.wo (geom n).index} := by
    ext o
    constructor
    · rintro ⟨P,d,rfl⟩
      exact ⟨P,Derives.single_cut d backward,rfl⟩
    · rintro ⟨P,d,rfl⟩
      exact ⟨P,Derives.single_cut d forward,rfl⟩
  rw [eq]
  exact geom_single K n one

theorem geom_calibrate (h : Bridge K F geom) (one : single K geom) :
    IsLUB (spectrum K (Set.range F)) alpha :=
  calibrate h one geom_epsilon_lub

theorem geom_calibrate_upper (h : Bridge K F geom) (one : upper K geom) :
    IsLUB (spectrum K (Set.range F)) alpha :=
  calibrate_upper h one (fun n => (geom_epsilon_lt n).le) geom_cofinal

/-- If the geometric axioms are themselves these indexed WO sentences,
both directions of the equivalence are automatic. -/
theorem geom_wo_calibrate
    (down : ∀ n, Derives K {K.wo (geom (n+1)).index} (K.wo (geom n).index))
    (one : upper K geom) :
    IsLUB (spectrum K (Set.range fun n => K.wo (geom n).index)) alpha :=
  geom_calibrate_upper K (fun n => K.wo (geom n).index)
    ⟨fun _ => .hyp rfl,fun _ => .hyp rfl,down⟩ one

/-- A finite derivation in the pair scheme always leaves room for a
strictly larger proven order, already among the canonical fragments. -/
theorem pair_no_max (h : Bridge K F pair) (one : upper K pair)
    {o : Ordinal.{0}} (ho : o ∈ spectrum K (Set.range F)) :
    ∃ n, (pair n).otp ∈ spectrum K (Set.range F) ∧ o < (pair n).otp := by
  rw [h.spectrum_eq] at ho
  obtain ⟨n,e⟩ := Set.mem_iUnion.mp ho
  refine ⟨n+1,h.otp_mem _,lt_of_le_of_lt (one n e) ?_⟩
  rw [pair_type,pair_type]
  exact fragment_separation (n+1)

end OneY.PairPTO.Calibration

#print axioms OneY.PairPTO.Calibration.geom_indices
#print axioms OneY.PairPTO.Calibration.geom_fragment
#print axioms OneY.PairPTO.Calibration.geom_calibrate_upper
