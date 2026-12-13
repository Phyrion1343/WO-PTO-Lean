import OneY.PairPTO.Supply
import Mathlib.SetTheory.Ordinal.FixedPoint

/-! The position of a diagonal control is an epsilon number. This needs
only the one-layer return rules and diagrams of size at most three. -/
namespace OneY.PairPTO

open Ordinal
open scoped Ordinal

noncomputable def epsilonAbove (a : Ordinal.{0}) : Ordinal.{0} :=
  nfp (fun x : Ordinal.{0} => ω ^ x) (Order.succ a)

theorem epsilonAbove_lt (a : Ordinal.{0}) : a < epsilonAbove a :=
  Order.succ_le_iff.mp (le_nfp _ _)

theorem epsilonAbove_fixed (a : Ordinal.{0}) :
    ω ^ epsilonAbove a = epsilonAbove a :=
  nfp_fp (isNormal_opow one_lt_omega0) _

theorem epsilonAbove_le {a b : Ordinal.{0}} (lt : a < b) (fix : ω ^ b = b) :
    epsilonAbove a ≤ b :=
  nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.succ_le_iff.mpr lt) fix.le

namespace Pair
variable {X : Type} {L : X → X → Prop} [IsWellOrder X L] {r k : Nat}
    (W : Pair r L) {t x b h : X}

private theorem total (a b : X) : L a b ∨ a = b ∨ L b a := by
  by_cases u : L a b
  · exact .inl u
  by_cases v : L b a
  · exact .inr (.inr v)
  exact .inr (.inl (Std.Trichotomous.trichotomous _ _ u v))

theorem room (ctrl : W.rel k t x b) (hx : L h x) :
    typein L h + ω ^ (typein L t) ≤ typein L x := by
  induction t using (IsWellFounded.wf (r := L)).induction generalizing x b h with
  | h t ih =>
    have low := (typein_lt_typein L).mpr hx
    by_cases z : typein L t = 0
    · rw [z,opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_iff.mpr low
    apply (Ordinal.add_le_iff (opow_ne_zero _ omega0_ne_zero)).mpr
    intro d hd
    obtain ⟨o,ho,n,hd'⟩ := (lt_omega0_opow z).mp hd
    obtain ⟨s,rfl⟩ := typein_surj L (ho.trans (typein_lt_type L t))
    have st := (typein_lt_typein L).mp ho
    have aux : ∀ m : Nat, ∃ y, L y x ∧
        typein L h + ω ^ (typein L s) * (m : Ordinal) ≤ typein L y := by
      intro m
      induction m with
      | zero => exact ⟨h,hx,by simp⟩
      | succ m prev =>
        obtain ⟨w,hw,below⟩ := prev
        obtain ⟨y,wy,yx,fact⟩ := W.supply (fun u v => _root_.trans u v)
          (fun a h => (IsWellFounded.wf (r := L)).asymmetric a a h h) total ctrl st hw
        refine ⟨y,yx,?_⟩
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        exact le_trans (add_le_add_left below _) (ih s st fact wy)
    obtain ⟨y,yx,le⟩ := aux n
    exact (add_lt_add_right hd' _).trans (lt_of_le_of_lt le ((typein_lt_typein L).mpr yx))

theorem fixed (ctrl : W.rel k x x b) : ω ^ (typein L x) = typein L x := by
  obtain ⟨h,hx⟩ := W.earlier ctrl
  exact le_antisymm (le_trans le_add_self (W.room ctrl hx))
    (isNormal_opow one_lt_omega0).strictMono.le_apply

end Pair
end OneY.PairPTO
#print axioms OneY.PairPTO.Pair.fixed
