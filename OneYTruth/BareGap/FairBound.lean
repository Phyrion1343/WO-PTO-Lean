import OneYTruth.BareGap.Flag

/-! The type of the fair order is strictly below the corresponding seed. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

open Ordinal
def matchAt (x : Dot r m) (b : ℕ × Scores) : Prop :=
  ∃ t, b.1 = (stage r m t).width+1 ∧ Flag x t b.2

theorem matchAt.next {b : ℕ × Scores} (hr : 0 < r) (g : matchAt x b) (l : y < x) :
    ∃ a, R r a b ∧ matchAt y a := by
  obtain ⟨t,e,h⟩ := g
  obtain ⟨v,F,d,k⟩ := h.descend hr l
  exact ⟨(_,F),show Scores.Round r b.1 b.2 _ _ from e.symm ▸ d,v,rfl,k⟩

theorem matchAt.acc {b : ℕ × Scores} (hr : 0 < r) (h : Acc (R r) b)
    (g : matchAt x b) : Acc (· < ·) x := by
  induction h generalizing x with
  | intro b _ ih =>
    constructor
    intro y p
    obtain ⟨a,d,e⟩ := g.next hr p
    exact ih a d e

theorem first_match (r : ℕ) (hm : 0 < m) :
    matchAt (original r (show m-1 < m by omega)) (start (m+1)) :=
  ⟨0,rfl,show m-1 < m by omega,Scores.initial_valid _ _,fun _ _ _ _ _ => rfl,Nat.succ_pos _⟩

theorem wf (hr : 0 < r) (hm : 0 < m) : WellFoundedLT (Dot r m) := by
  have h := matchAt.acc hr (b:=start (m+1)) (round_accessible hr _) (first_match r hm)
  refine ⟨⟨fun y => ?_⟩⟩
  rcases (top_dot y hm).eq_or_lt with e|l
  · exact e.symm ▸ h
  exact h.inv l

instance [WellFoundedLT (Dot r m)] : IsWellOrder (Dot r m) (· < ·) where
  wf := wellFounded_lt

variable [WellFoundedLT (Dot r m)]

theorem matchAt.rank {b : ℕ × Scores} (hr : 0 < r) (h : Acc (R r) b)
    (g : matchAt x b) : typein (α:=Dot r m) (· < ·) x ≤ h.rank := by
  induction h generalizing x with
  | intro b l ih =>
    apply le_of_forall_lt
    intro z p
    obtain ⟨y,rfl⟩ := typein_surj (α:=Dot r m) (· < ·) (p.trans (typein_lt_type (α:=Dot r m) (· < ·) x))
    obtain ⟨a,d,e⟩ := g.next hr ((typein_lt_typein (α:=Dot r m) (· < ·)).mp p)
    exact (ih a d e).trans_lt (Acc.rank_lt_of_rel (Acc.intro _ l) d)

theorem strict (hr : 0 < r) (hm : 0 < m) :
    type (α:=Dot r m) (· < ·) < seedRank (r+1) := by
  apply lt_of_le_of_lt _ (roundRank_lt hr (m+2))
  apply le_of_forall_lt
  intro z u
  obtain ⟨y,rfl⟩ := typein_surj (α:=Dot r m) (· < ·) u
  have e : typein (α:=Dot r m) (· < ·) (original r (show m-1 < m by omega)) ≤ roundRank hr (m+1) :=
    matchAt.rank hr (b:=start (m+1)) (round_accessible hr _) (first_match _ hm)
  apply lt_of_le_of_lt _ (roundRank_strict hr (Nat.lt_succ_self (m+1)))
  rcases (top_dot y hm).eq_or_lt with h|h
  · rw [h]
    exact e
  exact ((typein_lt_typein (α:=Dot r m) (· < ·)).mpr h).le.trans e

#print axioms strict

end OneY.PairPTO.Ribbon
