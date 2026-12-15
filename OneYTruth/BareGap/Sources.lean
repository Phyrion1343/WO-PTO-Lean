import OneYTruth.BareGap.Tokens

/-! Recover the three possible sources for every numerical token across a copy, including every lower row of an old pair. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Standard
open Price (old old_of_ge old_of_lt old_lt old_strict)
open Score (Root Full)
variable {m n i j x y a b k c u h l z t : ℕ} {D : Scores}
variable {w K : Fin (d+m)} (q : Scores.Ready (d+1) m n D) (cu : c < u) (hu : u < n)
  (hk : k < d+1) (pay : j+1 ≤ D k c u)
include q cu hu hk pay

theorem old_source (hi : i < d+1) (xy : x < y) (my : y < n)
    (hr : 0 < r) (e : r ≤ Scores.copy D c u k j i (old c u x) (old c u y))
    (t : Root (Scores.copy D c u k j i) (n+(u-c)) (old c u x) r a)
    (eq : band d m i r = w.val) :
    ∃ b, (board d m).edge (num d n D) w b x y ∧ a ≤ old c u b := by
  let p := Scores.Prepare.one cu hu hk pay
  by_cases st : i = d
  · rw [p.static_row (by omega : i+1=d+1) xy.le] at e
    obtain ⟨b,⟨v,_⟩,_⟩ := q.shared hi xy.le my hr e
    have u₀ : Root (Scores.copy D c u k j i) (n+(u-c)) (old c u x) r (old c u b) := by
      have lt := v.1.le
      refine ⟨⟨p.mono lt,p.slot (xy.trans my),?_⟩,?_⟩
      · rw [p.static_row (by omega : i+1=d+1) lt,p.static_row (by omega : i+1=d+1) le_rfl]
        exact v.1.score
      · rw [p.static_row (by omega : i+1=d+1) le_rfl]
        exact v.2
    exact ⟨_,to_edge hi xy my hr e v eq,(t.unique ((q.prepare p).valid.layer hi) u₀).le⟩
  have pos := hr.trans_le e
  have orig : 0 < D i x y := by
    rw [Scores.copy,Score.copy_old cu xy.le,(q.valid.layer hi).updated_pos (cu.trans hu)] at pos
    exact pos
  obtain ⟨b,⟨v,_⟩,_⟩ := q.shared hi xy.le my orig le_rfl
  have g := p.top_key q.valid hi xy.le v
  refine ⟨b,to_edge hi xy my orig le_rfl v ?_,?_⟩
  · simpa [band,show i < d by omega] using eq
  exact t.1.col_le ((q.prepare p).valid.layer hi) g.1 (by rw [t.2,g.2]; exact e)

theorem at_cut (xu : x < u) (cy : c < y) (my : y < n) (hr : 0 < r)
    (ex : r ≤ D i x u) (t : Root (D i) n x r a)
    (p : i < k ∨ i = k ∧ r ≤ j)
    (e : r ≤ Score.updated (D i) c u k i c y)
    (eq : band d m i r = w.val) :
    ∃ b, (board d m).edge (num d n D) w b c y ∧ a ≤ old c u b := by
  have hi : i < d+1 := by omega
  have v₀ := q.valid.layer hi
  by_cases ac : a < c
  · have l : r ≤ D i c y := by
      unfold Score.updated at e
      split at e
      · next v =>
        have := (q.split v.1.1 hk cu hu pay xu ex t).mp ac
        exact this.le.trans v.2
      exact e
    have ctl : r ≤ D i c u := by
      rcases p with z|⟨rfl,b⟩
      · rw [q.valid.lower z hk cu hu (by omega)]
        exact ((q.split z hk cu hu pay xu ex t).mp ac).le
      omega
    obtain ⟨b,⟨v,s⟩,_⟩ := q.shared hi cu.le hu hr ctl
    obtain rfl := (t.along v₀ xu.le hu ex).unique v₀ s
    exact ⟨a,to_edge hi cy my hr l v eq,(old_of_lt ac).symm.le⟩
  have lo : i < k := by
    rcases p with t'|⟨rfl,b⟩
    · exact t'
    exact (ac (q.freeze hi cu hu pay xu ex b t)).elim
  have l : D i c c ≤ D i c y := by
    have b : D i c c ≤ r := by
      have := (q.split lo hk cu hu pay xu ex t).not.mp ac
      omega
    unfold Score.updated at e
    split at e
    · exact ‹Score.branch (D i) c k i c ∧ _›.2
    exact b.trans e
  have pos := v₀.diag (cu.trans hu)
  have root : Root (D i) n c (D i c c) c := ⟨.refl (cu.trans hu),rfl⟩
  refine ⟨c,to_edge hi cy my pos l root ((same_band lo hk).trans eq),?_⟩
  have := t.1.le
  rw [old_of_ge le_rfl]
  omega

theorem cross (ctl : Root (D k) n u (j+1) b) (ek : band d m k (j+1) = K.val)
    (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (my : y < n) (hr : 0 < r)
    (t : Root (D i) n x r a) (e : r ≤ Scores.copy D c u k j i x (old c u y))
    (eq : band d m i r = w.val) :
    (board d m).Source d (num d n D) K b c u (old c u) w a x (old c u y) := by
  rw [Scores.copy,Score.copy_cross cu cx xu cy,Score.seam] at e
  obtain ⟨⟨cap,ex⟩,ey⟩ := (le_min_iff.mp e).imp_left le_min_iff.mp
  have p : i < k ∨ i = k ∧ r ≤ j := by
    unfold Score.cap at cap
    split at cap
    · exact .inl (by omega)
    split at cap <;> omega
  have hi : i < d+1 := by omega
  refine .inr (.inr ⟨to_edge hi xu hu hr ex t eq,earlier hi hk hr p eq ek ?_,?_⟩)
  · rintro rfl
    have z := t.along (q.valid.layer hi) xu.le hu ex
    exact z.1.col_lt (q.valid.layer hi) ctl.1 (by rw [z.2,ctl.2]; omega)
  rcases cy.eq_or_lt with rfl|lt
  · exact .inl rfl
  obtain ⟨p,v,l⟩ := at_cut q cu hu hk pay xu lt my hr ex t p ey eq
  exact .inr ⟨p,y,v,rfl,l⟩

#print axioms cross
#print axioms old_source
end Standard

end OneY.PairPTO.ACA.Geo.Mixed
