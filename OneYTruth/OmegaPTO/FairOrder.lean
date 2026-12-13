import OneYTruth.OmegaPTO.FairSchedule
import OneYTruth.OmegaPTO.TableBound

namespace OmegaY.PTO.Fair
open Keys OneY.PairPTO Ordinal
noncomputable section
variable {K r i j x y m n : Nat}

def Lt (K r x y : Nat) : Prop := ∃ m, (atTime K r m).Before x y

theorem at_iff (a : x < (atTime K r m).n) (b : y < (atTime K r m).n) :
    Lt K r x y ↔ (atTime K r m).pos x < (atTime K r m).pos y := by
  constructor
  · rintro ⟨n,e⟩
    rcases le_total n m with l|l
    · exact ((stable l e.1 e.2.1).mpr e).2.2
    · exact ((stable l a b).mp e).2.2
  · exact fun h => ⟨m,a,b,h⟩

theorem by_time (l : x ≤ m) : x < (atTime K r m).n := l.trans_lt (born K r m)

theorem lt_iff (K r x y : Nat) :
    Lt K r x y ↔ (atTime K r (max x y)).pos x < (atTime K r (max x y)).pos y :=
  at_iff (by_time (le_max_left _ _)) (by_time (le_max_right _ _))

theorem lt_total (K r x y : Nat) : Lt K r x y ∨ x = y ∨ Lt K r y x := by
  let m := max x y
  have a : x < (atTime K r m).n := by_time (le_max_left _ _)
  have b : y < (atTime K r m).n := by_time (le_max_right _ _)
  rw [at_iff a b,at_iff b a]
  exact (lt_trichotomy _ _).imp_right (Or.imp_left ((atTime K r m).unique a b))

theorem last_position (K r m : Nat) :
    (atTime K r m).pos 1 + 1 = (atTime K r m).n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let d := event K r m
    have l : d.c < (atTime K r m).pos 1 := by
      have u := d.un
      have v := d.cu
      change d.u < (atTime K r m).n at u
      omega
    rw [next,d.position (run K r m).pulse.2.1,old_ge l.le]
    change _ = (atTime K r m).n + (d.u-d.c)
    omega

def birth (x : Nat) := if x = 1 then 0 else x

theorem alive (h : birth x ≤ m) : x < (atTime K r m).n := by
  by_cases l : x = 1
  · exact l.symm ▸ (run K r m).pulse.2.1
  · exact by_time (show x ≤ m by simpa [birth,l] using h)

def address (K r : Nat) : (program K r).Address (Lt K r) 1 where
  born := birth
  pos m := (atTime K r m).pos
  bound {m x} h := (atTime K r m).slot (alive h)
  order a b l := (at_iff (alive a) (alive b)).mp l
  stable {m x} h := (event K r m).position (alive h)
  top := rfl
  init := rfl
  last x := by
    have a := born K r x
    have b := (run K r x).pulse.2.1
    have l := last_position K r x
    have u := (atTime K r x).slot a
    rcases lt_or_eq_of_le (show (atTime K r x).pos x ≤ (atTime K r x).pos 1 by omega) with t|t
    · exact .inr ⟨x,a,b,t⟩
    · exact .inl ((atTime K r x).unique a b t)

theorem conditional_wo (h : Seven K (2*(r+1)+1)) : WellFounded (Lt K r) :=
  (address K r).wellFounded h

end
end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.address