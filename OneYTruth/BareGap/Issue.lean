import OneYTruth.BareGap.Live

/-! Issuing the initial labels by the star edge in the arithmetic model. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Start
variable {W : Ledger M d (r+1)} {B : Board N r} (s : Start W)

structure Line (n v : N) : Prop where
  order : Inc M W.L n v
  low : ∀ ⦃i⦄, i < n → W.L (M.atIndex v i) s.p
  out : ∀ (k : Fin r) ⦃i⦄, i < n → W.R k.castSucc (M.atIndex v i) (M.atIndex v i) s.p
  inner : ∀ (k : Fin r) ⦃i j⦄, i < j → j < n →
    W.R k.castSucc (M.atIndex v i) (M.atIndex v i) (M.atIndex v j)

theorem snoc {v n x : N} (o : Inc M W.L n v)
    (l : ∀ i, i < n → W.L (M.atIndex v i) x) :
    ∃ w, Inc M W.L (M.S n) w ∧ M.atIndex w n = x ∧
      ∀ i, i < n → M.atIndex w i = M.atIndex v i := by
  obtain ⟨w,b,p⟩ := M.append v n x
  refine ⟨w,?_,b,p⟩
  intro i j ij t
  rw [p _ (ij.trans_le (M.lt_next_iff.mp t))]
  rcases M.cleave t with t|rfl
  · rw [p _ t]
    exact o ij t
  rw [b]
  exact l _ ij

theorem grow {n v : N} (q : s.Line n v) : ∃ w, s.Line (M.S n) w := by
  obtain ⟨f,o,p,h⟩ := snoc q.order (x := s.p) (fun _ l => q.low l)
  have low : ∀ i, i < M.S n → W.L (M.atIndex f i) s.E := by
    intro i l
    rcases M.cleave l with t|rfl
    · rw [h i t]
      exact W.trans (q.low t) s.lt
    rw [p]
    exact s.lt
  obtain ⟨g,j,t,u⟩ := snoc o low
  have a := (u n (M.lt_next n)).trans p
  have b (i) (l : i < n) := (u i (l.trans (M.lt_next n))).trans (h i l)
  have e : W.R (Fin.last r) (M.atIndex g n) (M.atIndex g n) (M.atIndex g (M.S n)) := by
    rw [a,t]
    exact s.init _
  obtain ⟨w,rp⟩ := W.reply le_rfl (M.lt_next n) j e
  refine ⟨w,rp.order,?_,?_,?_⟩
  · intro i l
    rw [← a]
    exact rp.bound l
  · intro k i l
    rcases M.cleave l with t'|rfl
    · rw [rp.same t',b i t']
      exact q.out k t'
    rw [← a]
    apply rp.ends le_rfl l (.inl (Fin.castSucc_lt_last _))
    rw [a,t]
    exact s.init _
  intro k i z l m
  apply rp.inner le_rfl l m
  rw [b _ (l.trans_le (M.lt_next_iff.mp m))]
  rcases M.cleave m with t'|rfl
  · rw [b _ t']
    exact q.inner k l t'
  rw [a]
  exact q.out k l

def numeral (M : Geo.Model N) : ℕ → N
  | 0 => 0
  | n+1 => M.S (numeral M n)

theorem batch (m : ℕ) : ∃ v, s.Line (numeral M m) v := by
  induction m with
  | zero =>
    exact ⟨0,fun _ y _ h => ((M.zero y).not_gt h).elim,
      fun x h => ((M.zero x).not_gt h).elim,fun _ x h => ((M.zero x).not_gt h).elim,
      fun _ _ y _ h => ((M.zero y).not_gt h).elim⟩
  | succ m ih =>
    obtain ⟨v,p⟩ := ih
    exact s.grow p

theorem live {m : ℕ} {z : N} (a : B.Init (numeral M m) z) : B.Live W z s.p := by
  obtain ⟨v,j⟩ := s.batch m
  obtain ⟨t,e,h⟩ := a
  rw [← e] at j
  refine ⟨v,⟨t,j.order,?_⟩,fun _ l => j.low l⟩
  intro i p x y a
  obtain ⟨l,k,q⟩ := h _ _ _ _ a
  exact W.weaken (fun _ => l.eq_or_lt.imp (congrArg _) fun b =>
    j.order b (k.trans q)) (j.inner i k q)

#print axioms live
end Start

end OneY.PairPTO.ACA.Geo.Mixed
