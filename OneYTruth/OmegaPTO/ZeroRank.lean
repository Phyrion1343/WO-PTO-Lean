import OneYTruth.OmegaPTO.ZeroPay

namespace OmegaY.PTO.Zero
open Fair OneY.PairPTO Ordinal

variable {r o m n x y : Nat} {D : Scores} {s : Stage 0 r}

theorem Mark.reset (h : Mark o s x D) (hy : y < s.n) (l : s.pos y < s.pos x) :
    ∃ E, Scores.Round 1 (endAt o s+1) D (endAt o s+1) E ∧ Mark o s y E := by
  have xz := col_lt (o:=o) h.live
  have yx : col o s y < col o s x := Nat.add_lt_add_left l _
  have p := Scores.Prepare.one xz (Nat.lt_succ_self _) (show 0 < 1 by decide)
    (show 0+1 ≤ D 0 (col o s x) (endAt o s) from h.terminal)
  have r : Scores.Round 1 (endAt o s+1) D (endAt o s+1)
      (Scores.copy D (col o s x) (endAt o s) 0 0) := ⟨_,_,_,p,by omega,rfl⟩
  refine ⟨_,r,r.valid h.valid,?_,?_,hy,?_⟩
  · intro a b oa ab bn
    rw [Scores.copy,Score.copy_internal bn]
    exact h.base oa ab bn
  · intro j t a b v
    have bn : o+b < endAt o s := Nat.add_lt_add_left (s.good.valid v).2.2.2 _
    rw [Scores.copy,Score.copy_internal bn]
    exact h.link v
  · have k := keep (D:=D) (j:=0) xz yx.le
    rw [OneY.PairPTO.Price.old_of_lt yx,OneY.PairPTO.Price.old_cut xz] at k
    rw [k]
    exact h.base (Nat.le_add_right _ _) yx.le xz

theorem Mark.wait (h : Mark o (atTime 0 r m) x D) (l : m ≤ n) :
    ∃ E e, Scores.Prepare 1 (endAt o (atTime 0 r m)+1) D (endAt o (atTime 0 r n)+1) E e ∧
      Mark o (atTime 0 r n) x E := by
  induction n,l using Nat.le_induction with
  | base => exact ⟨_,_,.refl,h⟩
  | succ n _ ih =>
    obtain ⟨E,e,p,a⟩ := ih
    obtain ⟨F,f,q,b⟩ := a.pay (event 0 r n)
    exact ⟨_,_,p.trans q,b⟩

theorem Mark.descend (h : Mark o (atTime 0 r m) x D) (l : Fair.Lt 0 r y x) :
    ∃ n E, Scores.Round 1 (endAt o (atTime 0 r m)+1) D (endAt o (atTime 0 r n)+1) E ∧
      Mark o (atTime 0 r n) y E := by
  obtain ⟨F,f,p,a⟩ := h.wait (le_max_left m y)
  have b : y < (atTime 0 r (max m y)).n := by_time (le_max_right _ _)
  obtain ⟨E,t,k⟩ := a.reset b ((at_iff b a.live).mp l)
  exact ⟨_,_,p.before_round t,k⟩

theorem Mark.rank (h : Mark o (atTime 0 r m) x D)
    (a : Acc (R 1) (endAt o (atTime 0 r m)+1,D)) :
    typein (Fair.Lt 0 r) x ≤ a.rank := by
  induction x using (Fair.wellFounded 0 r).induction generalizing m D with
  | h x ih =>
    apply le_of_forall_lt
    intro b l
    obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ x))
    have t := (typein_lt_typein _).mp l
    obtain ⟨n,E,v,f⟩ := h.descend t
    have q : R 1 (endAt o (atTime 0 r n)+1,E) (endAt o (atTime 0 r m)+1,D) := v
    exact (ih y t f (a.inv q)).trans_lt (Acc.rank_lt_of_rel a q)

theorem fair_lt (r : Nat) : type (Fair.Lt 0 r) < seedRank 2 := by
  let n := endAt (r+1) (atTime 0 r 0)+1
  have z : 0 < 1 := by decide
  have e : typein (Fair.Lt 0 r) 1 ≤ roundRank z n := (mark_start r).rank (round_accessible z n)
  refine lt_of_le_of_lt ?_ (roundRank_lt z (n+1))
  apply le_of_forall_lt
  intro b l
  obtain ⟨x,rfl⟩ := typein_surj _ l
  have p : typein (Fair.Lt 0 r) x ≤ typein (Fair.Lt 0 r) 1 := by
    rcases (address 0 r).last x with t|t
    · exact (congrArg _ t).le
    · exact ((typein_lt_typein _).mpr t).le
  exact (p.trans e).trans_lt (roundRank_strict z (Nat.lt_succ_self _))

theorem scale_le : scale 0 ≤ seedRank 2 := by
  apply (fair_lub _).2
  rintro _ ⟨r,rfl⟩
  exact (fair_lt _).le

end OmegaY.PTO.Zero
#print axioms OmegaY.PTO.Zero.scale_le

