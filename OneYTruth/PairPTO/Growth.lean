import OneYTruth.PairPTO.Rank
import OneY.PairPTO.Guard
import Mathlib.SetTheory.Ordinal.Exponential

/-! Exponential growth of round ranks by real payments from a new marker.
Only prefix data of earlier copies are needed during the induction. -/
namespace OneY.PairPTO
open Ordinal Scores
open scoped Ordinal

namespace Guard
variable {s c n m u : Nat} {D E F : Scores} {γ β : Ordinal.{0}}

/-- A lower bound insensitive to all entries outside the retained prefix. -/
def Budget (s c : Nat) (E : Scores) (γ : Ordinal.{0}) : Prop :=
  ∀ F, PrefixEq s c E F → ∀ a : Acc (R s) (c,F), γ ≤ a.rank

theorem Budget.transport (h : Budget s c E γ) (p : PrefixEq s c E F) :
    Budget s c F γ := by
  intro G q
  exact h G (fun i xy y => (p i xy y).trans (q i xy y))

private theorem stack (hs : 0 < s) (g : Guard s c n D E) (u_lt : u < n)
    (h : Budget s c E γ)
    (gain : ∀ {z G δ}, Guard s z u D G → Budget s z G δ →
      ∀ a : Acc (R s) (z+1+u,G), δ + β ≤ a.rank)
    (k : Nat) :
    ∃ z G f, Prepare s (c+1+n) E (z+1+n) G f ∧ Guard s z n D G ∧
      Budget s z G (γ + β * (k : Ordinal)) := by
  induction k with
  | zero =>
    refine ⟨c,E,id,.refl,g,?_⟩
    simpa using h
  | succ k ih =>
    obtain ⟨z,G,f,p,b,old⟩ := ih
    obtain ⟨H,e,q,pre,new⟩ := b.repeatOne hs u_lt
    refine ⟨z+1+u,H,_,p.trans q,new,?_⟩
    intro J hJ a
    have eq : PrefixEq s (z+1+u) G J := fun i xy y => (pre i xy y).trans (hJ i xy y)
    rw [Nat.cast_succ,mul_add_one,← add_assoc]
    exact gain ((b.restrict (Nat.le_of_lt u_lt)).transport hs eq)
      (old.transport (fun i xy y => eq i xy (by omega))) a

/-- Each copy adds the full lower bound for the simulated table to its
left prefix. The new guard can issue arbitrarily many copies before trimming. -/
theorem growth (hs : 0 < s) {b : Nat × Scores} (small : Acc (R s) b)
    (d : Valid b.2 s b.1) (g : Guard s c b.1 b.2 E) (h : Budget s c E γ)
    (a : Acc (R s) (c+1+b.1,E)) :
    γ + ω ^ small.rank ≤ a.rank := by
  induction small generalizing c E γ with
  | intro b children ih =>
    let small : Acc (R s) b := .intro b children
    change γ + ω ^ small.rank ≤ a.rank
    by_cases zero : small.rank = 0
    · rw [zero,opow_zero,← Order.succ_eq_add_one]
      have cut : R s (c,E) (c+1+b.1,E) := ⟨_,_,_,.refl,by dsimp; omega,rfl⟩
      exact Order.succ_le_iff.mpr (lt_of_le_of_lt (h E (fun _ _ _ => rfl) (a.inv cut))
        (a.rank_lt_of_rel cut))
    apply (Ordinal.add_le_iff (opow_ne_zero _ omega0_ne_zero)).mpr
    intro ξ less
    obtain ⟨o,ho,k,lt⟩ := (lt_omega0_opow zero).mp less
    rw [Acc.rank_eq,Ordinal.lt_iSup_iff] at ho
    obtain ⟨⟨⟨m,F⟩,step⟩,below⟩ := ho
    have ob := Order.lt_succ_iff.mp below
    have ih' := @ih (m,F) step
    obtain ⟨l,H,e,p,ml,eq⟩ := step
    change F = H at eq
    subst H
    have val := (p.valid d).trim (Nat.le_of_lt ml)
    obtain ⟨G,f,run,pre,guard⟩ := g.lift d p
    have gain : ∀ {z J δ}, Guard s z m F J → Budget s z J δ →
        ∀ v : Acc (R s) (z+1+m,J), δ + ω ^ o ≤ v.rank := by
      intro z J δ gj bj v
      exact le_trans (add_le_add_right (opow_le_opow_right omega0_pos ob) _)
        (ih' val gj bj v)
    obtain ⟨z,J,e',copies,_,budget⟩ := stack hs guard ml (h.transport pre) gain k
    have cut : R s (z,J) (c+1+b.1,E) := ⟨_,_,_,run.trans copies,by dsimp; omega,rfl⟩
    exact (add_lt_add_right lt _).trans
      (lt_of_le_of_lt (budget J (fun _ _ _ => rfl) (a.inv cut)) (a.rank_lt_of_rel cut))

end Guard

theorem roundRank_growth {s : Nat} (hs : 0 < s) (n : Nat) :
    ω ^ roundRank hs n ≤ roundRank hs (n+1) := by
  have budget : Guard.Budget s 0 Scores.initial 0 := by
    intro _ _ _
    exact zero_le
  rw [show n+1 = 0+1+n by omega]
  exact le_trans le_add_self (Guard.growth hs (b := start n) (round_accessible hs n)
    (initial_valid s n) (Guard.initial s n) budget (round_accessible hs (0+1+n)))

end OneY.PairPTO
#print axioms OneY.PairPTO.roundRank_growth
