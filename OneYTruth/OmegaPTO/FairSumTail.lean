import OneYTruth.OmegaPTO.FairExact

/-!
# The last two points of the fair order

A fresh batch is inserted before the cut. Since the cut lies strictly
before the target it never separates the original two points. Their
positions recover the penultimate epsilon number and the final +2.
-/
namespace OmegaY.PTO.Fair
open Ordinal OneY.PairPTO
open scoped Ordinal

variable {K r x : Nat}

theorem adjacent (K r m : Nat) :
    (atTime K r m).pos 0 + 1 = (atTime K r m).pos 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let d := event K r m
    have cu := d.cu
    have un : d.u < (atTime K r m).n := d.un
    have last := last_position K r m
    have c : d.c ≤ (atTime K r m).pos 0 := by omega
    have b : d.c ≤ (atTime K r m).pos 1 := by omega
    rw [next,d.position (run K r m).pulse.1,d.position (run K r m).pulse.2.1,
      old_ge c,old_ge b]
    rw [← ih]; omega

theorem before_zero (h : Lt K r x 1) : Lt K r x 0 ∨ x = 0 := by
  obtain ⟨m,a,_,l⟩ := h
  have e := adjacent K r m
  have p := (run K r m).pulse.1
  rcases lt_or_eq_of_le (show (atTime K r m).pos x ≤ (atTime K r m).pos 0 by omega) with v|v
  · exact .inl ⟨m,a,p,v⟩
  · exact .inr ((atTime K r m).unique a p v)

noncomputable def gamma (K r : Nat) := typein (Lt K r) 0

theorem gamma_fixed (K r : Nat) :
    ω ^ gamma (K+1) r = gamma (K+1) r := by
  let o := IsWellOrder.linearOrder (Lt (K+1) r)
  let d : @Naming (K+1) r Nat o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @Bands.fixed Nat o K r ⟨wellFounded (K+1) r⟩ d.witness

theorem gamma_positive (K r : Nat) : 0 < gamma (K+1) r :=
  (opow_pos _ omega0_pos).trans_eq (gamma_fixed _ _)

theorem typein_last (K r : Nat) : typein (Lt K r) 1 = Order.succ (gamma K r) := by
  have p : Lt K r 0 1 := ⟨0,(run K r 0).pulse.1,(run K r 0).pulse.2.1,by
    change 0 < 1
    decide⟩
  refine le_antisymm ?_ (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr p))
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
  rcases before_zero ((typein_lt_typein _).mp l) with h|rfl
  · exact Order.lt_succ_of_le ((typein_lt_typein _).mpr h).le
  · exact Order.lt_succ _

theorem tail (K r : Nat) : type (Lt K r) = gamma K r + 2 := by
  have e : type (Lt K r) = Order.succ (typein (Lt K r) 1) := by
    refine le_antisymm ?_ (Order.succ_le_iff.mpr (typein_lt_type _ _))
    apply le_of_forall_lt
    intro a l
    obtain ⟨x,rfl⟩ := typein_surj _ l
    rcases (address K r).last x with h|h
    · rw [h]; exact Order.lt_succ _
    · exact Order.lt_succ_of_le ((typein_lt_typein _).mpr h).le
  rw [e,typein_last,Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc,one_add_one_eq_two]

theorem gamma_gap (K r : Nat) : type (Lt K r) < gamma K (r+1) := by
  let o := IsWellOrder.linearOrder (Lt K (r+1))
  let d : @Naming K (r+1) Nat o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  rw [type_eq_mu]
  have w : @WellFoundedLT Nat o.toLT := ⟨wellFounded K (r+1)⟩
  exact @Bands.smaller Nat o K (r+1) d.witness w inferInstance

end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.tail
#print axioms OmegaY.PTO.Fair.gamma_fixed
#print axioms OmegaY.PTO.Fair.gamma_gap
