import OneYTruth.BareGap.Sources

/-! Realizing the numerical copy certificates on the finite script interpreter. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Standard
open Price (old old_of_ge old_of_lt old_lt old_strict)
open Score (Root Full)
variable {m n i j x y a b k c u h l z t : ℕ} {D : Scores}
variable {w K : Fin (d+m)} (q : Scores.Ready (d+1) m n D) (cu : c < u) (hu : u < n)
  (hk : k < d+1) (pay : j+1 ≤ D k c u)
include q cu hu hk pay

theorem recover (ctl : Root (D k) n u (j+1) b) (ek : band d m k (j+1) = K.val)
    (e : (board d m).edge (num d (n+(u-c)) (Scores.copy D c u k j)) w a x y) :
    (board d m).Source d (num d n D) K b c u (old c u) w a x y := by
  obtain ⟨i,r,hi,xy,my,hr,pos,t,eq⟩ := of_edge e
  by_cases ly : y < u
  · have lx := xy.trans ly
    have la := t.1.le.trans_lt lx
    have b := t.1.score
    have z := t.2
    simp only [Scores.copy,Score.copy_internal ly,Score.copy_internal lx,
      Score.copy_internal la] at b z pos
    exact .inl ⟨ly,to_edge hi xy (ly.trans hu) hr pos ⟨⟨t.1.le,lx.trans hu,b⟩,z⟩ eq⟩
  let v := y-(u-c)
  have cv : c ≤ v := by unfold v; omega
  have mv : v < n := by unfold v; omega
  have ey : y = old c u v := by rw [old_of_ge cv]; unfold v; omega
  rw [ey] at pos ⊢
  by_cases l : x < c ∨ u ≤ x
  · obtain ⟨s,f,lt⟩ : ∃ s, x = old c u s ∧ s < v := by
      rcases l with z|z
      · exact ⟨_,(old_of_lt z).symm,z.trans_le cv⟩
      exact ⟨x-(u-c),by rw [old_of_ge (by omega)]; omega,by unfold v; omega⟩
    rw [f] at t pos ⊢
    obtain ⟨b,h,p⟩ := old_source q cu hu hk pay hi lt mv hr pos t eq
    exact .inr (.inl ⟨b,s,v,h,rfl,rfl,p⟩)
  have cx : c ≤ x := by omega
  have xu : x < u := by omega
  have au := t.1.le.trans_lt xu
  have b := t.1.score
  have z := t.2
  simp only [Scores.copy,Score.copy_internal xu,Score.copy_internal au] at b z
  exact cross q cu hu hk pay ctl ek cx xu cv mv hr ⟨⟨t.1.le,xu.trans hu,b⟩,z⟩ pos eq

theorem fire (mark : (board d m).mark (num d (n+(u-c)) (Scores.copy D c u k j))) :
    (board d m).Fire RawModel.full d (num d n D)
      (num d (n+(u-c)) (Scores.copy D c u k j)) := by
  obtain ⟨b,⟨v,g⟩,_⟩ := q.shared hk cu.le hu (Nat.succ_pos j) pay
  have bound (e : k = d) : j+1 ≤ m :=
    (pay.trans ((q.valid.layer hk).bound_le cu.le hu)).trans
      (q.static k (by omega) c (cu.trans hu))
  let K := tier d m k (j+1) hk (Nat.succ_pos _) bound
  obtain ⟨a,p⟩ := RawModel.full.collect (f := old c u) trivial n
  have s (x) (l : x < (board d m).width (num d n D)) : x < n := by simpa using l
  have nc := cu.trans hu
  have cut : old c u c = u := by rw [old_of_ge le_rfl]; omega
  refine ⟨K,b,c,u,a,to_edge hk cu hu (Nat.succ_pos j) pay v rfl,mark,?_,?_,?_,?_,?_,?_⟩
  · intro x e
    rw [width,p _ (s _ e)]
    exact old_lt (s _ e)
  · intro x y xy yn
    rw [p _ (xy.trans (s _ yn)),p _ (s _ yn)]
    exact old_strict xy
  · intro x l
    rw [p _ (l.trans nc),old_of_lt l]
  · exact (p _ nc).trans cut
  · intro y uy en
    rw [width] at en
    refine ⟨y-(u-c),by omega,by rw [width]; omega,?_⟩
    rw [p _ (by omega),old_of_ge (by omega)]
    omega
  intro i l x y e
  rcases recover q cu hu hk pay g (w := i) (K := K) rfl e with f|⟨a,i,j,h,t,r,m'⟩|⟨a,z,f⟩
  · exact .inl f
  · obtain ⟨ai,ij,jn⟩ := shape _ _ _ _ _ _ _ h
    have m := s _ jn
    refine .inr (.inl ⟨a,i,j,h,?_,?_,?_⟩)
    · rwa [p _ (ij.trans m)]
    · rwa [p _ m]
    · rwa [p _ (ai.trans_lt (ij.trans m))]
  refine .inr (.inr ⟨a,z,?_⟩)
  rcases f with e|⟨l,j,h,r,m⟩
  · exact .inl (e.trans (p _ nc).symm)
  obtain ⟨lc,_,jn⟩ := shape _ _ _ _ _ _ _ h
  exact .inr ⟨l,j,h,r.trans (p _ (s _ jn)).symm,m.trans_eq (p _ (lc.trans_lt nc)).symm⟩

#print axioms fire
end Standard

end OneY.PairPTO.ACA.Geo.Mixed
