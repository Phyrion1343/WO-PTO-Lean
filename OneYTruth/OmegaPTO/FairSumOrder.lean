import OneYTruth.OmegaPTO.FairSumPR
import OneYTruth.OmegaPTO.FairSumTail
import OneYTruth.OmegaPTO.ReflectionExact

/-! The computable ordinal sum of the fair fragments has exactly the
order type of the external scheme's WO ordinal. The numerical result
does not identify this scheme with a single universal axiom. -/
namespace OmegaY.PTO
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open scoped Ordinal

namespace Fair

theorem band_lt_scale (K r : Nat) : type (Lt K r) < scale K :=
  (gamma_gap K r).trans_le ((typein_lt_type _ _).le.trans ((fair_lub K).1 ⟨r+1,rfl⟩))

theorem scale_fixed (K : Nat) : ω ^ scale K = scale K := by
  cases K with
  | zero => exact Zero.epsilon
  | succ K =>
    apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
    have e : ω ^ scale (K+1) = ⨆ r, ω ^ mu (K+1) (r+1) :=
      (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small
    rw [e,Ordinal.iSup_le_iff]
    intro r
    rw [← type_eq_mu]
    exact (opow_le_opow_right omega0_pos (gamma_gap (K+1) r).le).trans
      ((gamma_fixed _ _).le.trans ((typein_lt_type _ _).le.trans (band_lt_scale _ _).le))

namespace Sum
noncomputable section

def partialSum (K : Nat) : Nat → Ordinal.{0}
  | 0 => 0
  | i+1 => partialSum K i + type (Lt K i)

theorem mono (K : Nat) : Monotone (partialSum K) :=
  monotone_nat_of_le_succ fun _ => le_self_add

theorem finite_bound (K i : Nat) : partialSum K i < scale K := by
  have p := isPrincipal_add_omega0_opow (scale K)
  rw [scale_fixed] at p
  induction i with
  | zero => exact (opow_pos _ omega0_pos).trans_eq (scale_fixed _)
  | succ i ih => exact p ih (band_lt_scale K i)

def atBand (K i x : Nat) := partialSum K i + typein (Lt K i) x

def value (K x : Nat) : Ordinal.{0} := atBand K x.unpair.1 x.unpair.2

theorem end_lt (K x : Nat) : value K x < partialSum K (x.unpair.1+1) := by
  rw [value,atBand,partialSum]
  exact add_lt_add_right (typein_lt_type _ _) _

theorem inc {K x y : Nat} (h : sequence K x y) : value K x < value K y := by
  rcases h with l | ⟨e,p⟩
  · exact (end_lt K x).trans_le ((mono K l).trans le_self_add)
  · rw [value,value,← e,atBand,atBand]
    exact add_lt_add_right ((typein_lt_typein _).mpr p) _

instance ordered (K : Nat) : IsWellOrder Nat (sequence K) where
  wf := Subrelation.wf (fun h => inc h) (InvImage.wf (value K) wellFounded_lt)
  trichotomous x y a b := by
    have e : x.unpair.1 = y.unpair.1 :=
      Nat.le_antisymm (Nat.le_of_not_gt fun l => b (.inl l))
        (Nat.le_of_not_gt fun l => a (.inl l))
    have f : x.unpair.2 = y.unpair.2 := by
      rcases lt_total K x.unpair.1 x.unpair.2 y.unpair.2 with h|h|h
      · exact (a (.inr ⟨e,h⟩)).elim
      · exact h
      · exact (b (.inr ⟨e.symm,e ▸ h⟩)).elim
    simpa using congrArg (fun t : Nat × Nat => Nat.pair t.1 t.2)
      (show x.unpair = y.unpair from Prod.ext e f)

theorem rank_bound (K x : Nat) : typein (sequence K) x ≤ value K x := by
  induction x using (ordered K).wf.induction with
  | h x ih =>
    apply le_of_forall_lt
    intro a l
    obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
    have q := (typein_lt_typein _).mp l
    exact (ih y q).trans_lt (inc q)

def block (K i : Nat) : Lt K i ↪r sequence K where
  toFun := Nat.pair i
  inj' := by intro x y h; simpa using congrArg Nat.unpair h
  map_rel_iff' := by
    intro x y
    change sequence K (Nat.pair i x) (Nat.pair i y) ↔ _
    simp [sequence]

theorem exact_type (K : Nat) : type (sequence K) = scale K := by
  apply le_antisymm _ ((fair_lub _).2 ?_)
  · apply le_of_forall_lt
    intro a l
    obtain ⟨x,rfl⟩ := typein_surj _ l
    exact (rank_bound K x).trans_lt ((end_lt K x).trans (finite_bound _ _))
  · rintro _ ⟨i,rfl⟩
    exact type_le_iff'.mpr ⟨block _ _⟩

def presentation (K : Nat) : Presentation :=
  Presentation.family (fun _ => sequence K) ((Code.sequence_pr K).comp
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (fun _ => ordered K) 0

theorem primitive (K : Nat) : NoSearch (presentation K).index :=
  Presentation.family_noSearch _ _ _ _

theorem pto (K : Nat) :
    woPTO aca₀ (theoryAt K) = (presentation K).otp ∧
    woPTO strongBase (theoryAt K) = (presentation K).otp :=
  ⟨(reflection_exact K).1.trans (exact_type K).symm,(reflection_exact K).2.trans (exact_type K).symm⟩

end
end Sum
end Fair
end OmegaY.PTO
#print axioms OmegaY.PTO.Fair.Sum.exact_type
#print axioms OmegaY.PTO.Fair.Sum.pto
