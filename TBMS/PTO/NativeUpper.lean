import TBMS.PTO.Ranks
import TBMS.PTO.Upper
import TBMS.PTO.Tower

namespace TBMS.PTO
open Native Bands Geometry Ordinal
noncomputable section
open Tower

theorem static_bound {X : Type} {R : X → X → Prop} [w : IsWellOrder X R]
    {L : Nat → Nat → Prop} [IsWellOrder Nat L] (W : Static L R)
    {k : Nat} (h : stage k < type L) : stage (k+1) < (stage k + 2) * type R := by
  obtain ⟨M,adm,m,b⟩ := carrier k
  have names (i : Set.Iic (stage k)) := typein_surj L (i.property.trans_lt h)
  choose e eq using names
  have he : ∀ ⦃a b⦄, a < b → L (e a) (e b) := by
    intro a b l
    exact (typein_lt_typein L).mp (by rw [eq,eq]; exact l)
  letI o := IsWellOrder.linearOrder R
  letI wf : WellFoundedLT X := ⟨w.wf⟩
  exact Static.lift_bound (X := X) W e he adm m (tower_regular k) b.le
    (native_stage_order (k+1)).accessible

theorem stage_bound (k : Nat) : stage k < delta := by
  induction k with
  | zero => exact stage_zero.trans_lt (one_lt_omega0.trans omega_lt)
  | succ k ih =>
    obtain ⟨n,l⟩ := Ordinal.lt_iSup_iff.mp (show stage k < ⨆ n, rank n from ih)
    letI : IsWellOrder Nat (Fair.Lt (rel n)) := wo (n+1)
    have b : stage (k+1) < (stage k+2)*rank (n+1) := static_bound (Fair.witness (rel n)) l
    have a := isPrincipal_add_omega0_opow delta
    rw [fixed] at a
    have m := isPrincipal_mul_omega0_opow_opow delta
    rw [fixed,fixed] at m
    exact b.trans (m (a ih (by simpa using (natCast_lt_omega0 2).trans omega_lt)) (below _))

theorem native_upper : tbmsType ≤ delta := by
  rw [tbmsType_eq]
  exact Ordinal.iSup_le_iff.mpr fun n => (stage_bound n).le

end
end TBMS.PTO
#print axioms TBMS.PTO.native_upper

