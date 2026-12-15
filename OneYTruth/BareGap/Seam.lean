import OneYTruth.BareGap.Reflection

/-! # One simultaneous response suffices at a seam
The three cases are the paying band, a strictly lower band, and a
strictly higher band. A raised lower-band seam can have a row higher
than the old edge c→y. Its key is still strictly below the label of c. -/
namespace OneY.PairPTO.Mixed
open Scores
open Price (old old_of_ge old_of_lt old_lt old_strict)
open Score (Root Full)
variable {X : Type} [LinearOrder X] {s m n i j r x y z a b k c u : ℕ}
  {f g : ℕ → X} {D : Scores} {W : Table X s m}

theorem Label.at_cut (q : Label W n D f) (h : Reply W n D c u k j f g)
    (cu : c < u) (hu : u < n) (hk : k < s) (pay : j+1 ≤ D k c u)
    (xu : x < u) (cy : c < y) (my : y < n) (hr : 0 < r)
    (ex : r ≤ D i x u) (t : Root (D i) n x r a)
    (p : i < k ∨ i = k ∧ r ≤ j)
    (e : r ≤ Score.updated (D i) c u k i c y) :
    W.rel i (g a) r (f c) (f y) := by
  have hi : i < s := by omega
  have d := q.ready.valid.layer hi
  have allow := Ready.allowedRow q.ready hi xu.le hu hr ex
  by_cases ac : a < c
  · have l : r ≤ D i c y := by
      unfold Score.updated at e
      split at e
      · next v =>
        have lo := v.1.1
        have := (q.ready.split lo hk cu hu pay xu ex t).mp ac
        exact this.le.trans v.2
      exact e
    have ctl : r ≤ D i c u := by
      rcases p with z|⟨rfl,b⟩
      · rw [q.ready.valid.lower z hk cu hu (by omega)]
        exact (q.ready.split z hk cu hu pay xu ex t).mp ac |>.le
      omega
    obtain ⟨b,⟨v,w⟩,_⟩ := q.ready.shared hi cu.le hu hr ctl
    obtain rfl := (t.along d xu.le hu ex).unique d w
    rw [h.fixed ac]
    exact q.edge hi cy my hr l v
  have lo : i < k := by
    rcases p with t'|⟨rfl,b⟩
    · exact t'
    exact (ac (q.ready.freeze hi cu hu pay xu ex b t)).elim
  have l : D i c c ≤ D i c y := by
    have b : D i c c ≤ r := by
      have := (q.ready.split lo hk cu hu pay xu ex t).not.mp ac
      omega
    unfold Score.updated at e
    split at e
    · exact ‹Score.branch (D i) c k i c ∧ _›.2
    exact b.trans e
  have pos := d.diag (cu.trans hu)
  have root : Root (D i) n c (D i c c) c := ⟨.refl (cu.trans hu),rfl⟩
  exact W.weaken allow (by omega) (fun _ => (h.below (t.1.le.trans_lt xu)).le)
    (q.edge hi cy my pos l root)

theorem Label.cross (q : Label W n D f) (h : Reply W n D c u k j f g)
    (cu : c < u) (hu : u < n) (hk : k < s) (pay : j+1 ≤ D k c u)
    (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (my : y < n) (hr : 0 < r)
    (t : Root (D i) n x r a)
    (e : r ≤ Scores.copy D c u k j i x (old c u y)) :
    W.rel i (g a) r (g x) (f y) := by
  rw [Scores.copy, Score.copy_cross cu cx xu cy,Score.seam] at e
  obtain ⟨⟨cap,ex⟩,ey⟩ := (le_min_iff.mp e).imp_left le_min_iff.mp
  have p : i < k ∨ i = k ∧ r ≤ j := by
    unfold Score.cap at cap
    split at cap
    · exact .inl (by omega)
    split at cap <;> omega
  have link := h.template (i := i) (by omega) xu hr ex t p
  rcases cy.eq_or_lt with rfl|lt
  · exact link
  exact W.trans link (q.at_cut h cu hu hk pay xu lt my hr ex t p ey)

theorem Label.old_edge (q : Label W n D f) (h : Reply W n D c u k j f g)
    (cu : c < u) (hu : u < n) (hk : k < s) (pay : j+1 ≤ D k c u)
    (hi : i < s) (xy : x < y) (my : y < n)
    (pos : 0 < Scores.copy D c u k j i (old c u x) (old c u y))
    (t : Root (Scores.copy D c u k j i) (n+(u-c)) (old c u x)
      (Scores.copy D c u k j i (old c u x) (old c u y)) a) :
    W.rel i (splice c u f g a) (Scores.copy D c u k j i (old c u x) (old c u y))
      (f x) (f y) := by
  have d := q.ready.valid.layer hi
  have p := Scores.Prepare.one cu hu hk pay
  have valid := (q.ready.prepare p).valid.layer hi
  have e : 0 < D i x y := by
    rw [Scores.copy, Score.copy_old cu xy.le,d.updated_pos (cu.trans hu)] at pos
    exact pos
  obtain ⟨b,⟨v,_⟩,_⟩ := q.ready.shared hi xy.le my e le_rfl
  have eq := t.unique valid (p.top_key q.ready.valid hi xy.le v)
  rw [eq,h.old cu]
  exact W.weaken (Ready.allowedRow (q.ready.prepare p) hi (p.mono xy.le)
    (p.slot my) pos le_rfl) (fun a => (p.static_row a xy.le).le) (fun _ => le_rfl)
    (q.edge hi xy my e le_rfl v)

theorem Label.copy (q : Label W n D f) (h : Reply W n D c u k j f g)
    (cu : c < u) (hu : u < n) (hk : k < s) (pay : j+1 ≤ D k c u) :
    Label W (n+(u-c)) (Scores.copy D c u k j) (splice c u f g) := by
  apply of_top (q.ready.copy cu hu hk pay) (h.splice_order cu q.ordered)
  intro i x y a hi xy my pos t
  by_cases ly : y < u
  · have lx := xy.trans ly
    have la := t.1.le.trans_lt lx
    have b := t.1.score
    have z := t.2
    simp only [Scores.copy,Score.copy_internal ly,Score.copy_internal lx,
      Score.copy_internal la,splice_left ly,splice_left lx,splice_left la] at b z pos ⊢
    exact h.internal hi xy ly pos le_rfl ⟨⟨t.1.le,lx.trans hu,b⟩,z⟩
  let v := y-(u-c)
  have cv : c ≤ v := by unfold v; omega
  have mv : v < n := by unfold v; omega
  have ey : y = old c u v := by rw [old_of_ge cv]; unfold v; omega
  rw [ey] at t pos ⊢
  rw [h.old cu]
  by_cases l : x < c ∨ u ≤ x
  · obtain ⟨w,e,lt⟩ : ∃ w, x = old c u w ∧ w < v := by
      rcases l with z|z
      · exact ⟨_,(old_of_lt z).symm,z.trans_le cv⟩
      exact ⟨x-(u-c),by rw [old_of_ge (by omega)]; omega,by unfold v; omega⟩
    rw [e] at t pos ⊢
    rw [h.old cu]
    exact q.old_edge h cu hu hk pay hi lt mv pos t
  have cx : c ≤ x := by omega
  have xu : x < u := by omega
  have au := t.1.le.trans_lt xu
  rw [splice_left xu,splice_left au]
  have b := t.1.score
  have z := t.2
  simp only [Scores.copy,Score.copy_internal xu,Score.copy_internal au] at b z
  exact q.cross h cu hu hk pay cx xu cv mv pos ⟨⟨t.1.le,xu.trans hu,b⟩,z⟩ le_rfl

#print axioms Label.copy
end OneY.PairPTO.Mixed
