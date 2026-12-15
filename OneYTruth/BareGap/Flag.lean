import OneY.PairPTO.Sentinel
import OneYTruth.BareGap.Rail

/-! One spare column suffices to replay descent in the fair order. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

variable {D E F : Scores} {n k : ℕ}

def Matches (n : ℕ) (D E : Scores) : Prop := ∀ i x y, x ≤ y → y < n → D i x y = E i x y

theorem Matches.copy (h : Matches n D E) {c u : ℕ} (g : c < u) (b : u < n) :
    Matches (n+(u-c)) (Scores.copy D c u k j) (Scores.copy E c u k j) := by
  intro i x y hx hy
  have lx : x-(u-c) < n := by omega
  have ly : y-(u-c) < n := by omega
  unfold Scores.copy Score.copy
  split
  · next p => exact h _ _ _ hx (by omega)
  split
  · next p => exact h _ _ _ (by omega) ly
  split
  · next p =>
    simp only [Score.seam,Score.cap,Score.updated,Score.branch,h i x u p.le b,
      h i u u le_rfl b,h i c c le_rfl (g.trans b),h i c _ (show c ≤ y-(u-c) by omega) ly]
    rfl
  simp only [Score.updated,Score.branch,h i c c le_rfl (g.trans b),h i c _ (show c ≤ x-(u-c) by omega) lx,h i _ _ (show x-(u-c) ≤ y-(u-c) by omega) ly,h i u u le_rfl b]
  rfl

theorem Matches.replay {e : ℕ → ℕ} (h : Matches n D E) (p : Scores.Prepare r n D k F e) :
    ∃ G, Scores.Prepare r (n+1) E (k+1) G e ∧ Matches k F G := by
  induction p with
  | refl => exact ⟨_,.refl,h⟩
  | @step n F e c u k j _ l t a b ih =>
    obtain ⟨G,q,g⟩ := ih
    rw [g _ _ _ l.le t] at b
    rw [show n+(u-c)+1=n+1+(u-c) by omega]
    exact ⟨_,.step q l (by omega) a b,g.copy l t⟩

structure Flag (x : Dot r m) (t : ℕ) (D : Scores) : Prop where
  born : x.Alive t
  valid : Scores.Valid D r ((stage r m t).width+1)
  same : Matches (stage r m t).width (stage r m t).D D
  rail : 0 < D 0 ((stage r m t).pos x.name) (stage r m t).width

theorem Flag.later (h : Flag x t D) (e : t ≤ l) :
    ∃ G f, Scores.Prepare r ((stage r m t).width+1) D ((stage r m l).width+1) G f ∧ Flag x l G := by
  obtain ⟨f,p,hf⟩ := prepare (r:=r) (m:=m) e
  obtain ⟨G,g,w⟩ := h.same.replay p
  refine ⟨_,_,g,h.born.mono e,g.valid h.valid,w,?_⟩
  have k := h.rail.trans_le (g.ge (born_le _ h.born).le)
  have last : f (stage r m t).width = (stage r m l).width := g.last (Nat.succ_pos _)
  rw [hf x.name h.born,← last]
  exact k

theorem Flag.descend (hr : 0 < r) (h : Flag x t D) (l : y < x) :
    ∃ v F, Scores.Round r ((stage r m t).width+1) D ((stage r m v).width+1) F ∧ Flag y v F := by
  obtain ⟨k,hk⟩ := y.born
  let v := max t k
  obtain ⟨G,f,p,w⟩ := h.later (le_max_left t k)
  have b : y.Alive v := Dot.Alive.mono hk (le_max_right _ _)
  let A := stage r m v
  let c := A.pos x.name
  have lt : A.pos y.name < c := (pos_lt b w.born).mp l
  have ca : c < A.width := born_le _ w.born
  have pay : 0+1 ≤ G 0 c A.width := w.rail
  have q := Scores.Prepare.one ca (Nat.lt_succ_self _) hr pay
  let F := Scores.copy G c A.width 0 0
  have step : Scores.Round r (A.width+1) G (A.width+1) F :=
    ⟨_,_,_,q,by omega,rfl⟩
  refine ⟨v,F,p.before_round step,b,step.valid w.valid,?_,?_⟩
  · intro i z u a b
    exact (w.same i z u a b).trans (Score.copy_internal b).symm
  have good := track r m v _ _ lt.le ca
  change 0 < A.D 0 (A.pos y.name) c at good
  rw [w.same 0 _ _ lt.le ca] at good
  change 0 < Score.copy (G 0) c A.width 0 0 0 (A.pos y.name) A.width
  have e := Score.copy_old (D:=G 0) (k:=0) (j:=0) (i:=0) ca lt.le
  rw [Price.old_of_lt lt,Price.old_cut ca,Score.updated_frozen lt] at e
  exact e.symm ▸ good

end OneY.PairPTO.Ribbon
