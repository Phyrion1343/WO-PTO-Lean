import OneY.PairPTO.NativeFence

/-!
# Relocating the old right endpoint

The untrimmed rightmost column has its original role in the score
calculus, even after several preparations. It need not be a column of
the finite expanded word. We separately track its full stored scores
and the visible scores, which stop just before this column.
-/
namespace OneY.PairPTO.Native.Blocks
open Numeric RootGeometry

variable {a : RootedRow} {i c x j k b p y q r s : Nat} {D E : Scores}

theorem raised_zero (A : Score) : raised A c x k i 0 p y = A p y := by
  simp [raised]

theorem raised_cut (A : Score) (lo : i < k) :
    raised A c x k i b c c = A c c + b*(A x x-A c c) := by
  simp [raised, Score.branch, lo]

theorem raised_end (h : BadAt a k j x c) (lo : i < k) :
    raised (scores a i) c x k i b x x =
      scores a i x x + b*(scores a i x x - scores a i c c) := by
  have lt : scores a i c x < scores a i x x :=
    (score_valid _ (x+1)).strict (before h) (Nat.lt_succ_self _)
  have eq := lower_full h lo
  have cx := before h
  unfold raised Score.branch
  rw [if_pos (by omega)]

theorem raised_succ (h : BadAt a k j x c) (i b : Nat) (cp : c ≤ p) :
    Score.updated (raised (scores a i) c x k i b) c x k i p y =
      raised (scores a i) c x k i (b+1) p y := by
  by_cases lo : i < k
  · let A := scores a i
    let R := raised A c x k i b
    have cc : R c c = A c c + b*(A x x-A c c) := raised_cut A lo
    have xx : R x x = A x x + b*(A x x-A c c) := raised_end h lo
    have br : Score.branch R c k i p ↔ Score.branch A c k i p := by
      change (i < k ∧ c ≤ p ∧ R c c ≤ raised A c x k i b c p) ↔
        (i < k ∧ c ≤ p ∧ A c c ≤ A c p)
      rw [cc]
      simp only [raised,Score.branch,lo,cp,Nat.le_refl,true_and]
      split <;> omega
    have hi : (Score.branch R c k i p ∧ R c c ≤ R p y) ↔
        (Score.branch A c k i p ∧ A c c ≤ A p y) := by
      rw [br,cc]
      change (_ ∧ _ ≤ raised A c x k i b p y) ↔ _
      by_cases ok : Score.branch A c k i p
      · simp only [raised,ok,true_and]; split <;> omega
      · simp only [ok,false_and]
    change Score.updated R c x k i p y = raised A c x k i (b+1) p y
    unfold Score.updated
    simp only [hi]
    rw [xx,cc]
    change (if Score.branch A c k i p ∧ A c c ≤ A p y then
      raised A c x k i b p y + _ else raised A c x k i b p y) = _
    simp only [raised,Nat.succ_mul]
    split <;> omega
  · have ge := Nat.le_of_not_gt lo
    rw [Score.updated_above ge,raised_above _ ge,raised_above _ ge]

theorem early_bound (h : BadAt a k j x c) (i b : Nat) (cp : c ≤ p)
    (pc : p < c+offset c x b) :
    score (expandedMountain a h i) p (c+offset c x b) ≤
      min (Score.cap (raised (scores a i) c x k i b) x k j i)
        (raised (scores a i) c x k i b c x) := by
  have cx := before h
  by_cases lo : i < k
  · have d := within h i b (Nat.le_refl c) (Nat.le_refl c) cx
    have lt := (score_valid (expandedMountain a h i) (c+offset c x b+1)).strict
      pc (Nat.lt_succ_self _)
    rw [d,raised_cut _ lo] at lt
    have strict : scores a i c x < scores a i x x :=
      (score_valid _ (x+1)).strict cx (Nat.lt_succ_self _)
    have eq := lower_full h lo
    have full : raised (scores a i) c x k i b c x =
        raised (scores a i) c x k i b c c := by unfold raised; rw [eq]
    rw [full,Score.cap,if_pos lo,raised_end h lo,raised_cut _ lo]
    omega
  rw [Score.cap,if_neg lo,raised_above _ (Nat.le_of_not_gt lo)]
  rw [expandedMountain,dif_neg lo]
  by_cases eq : i = k
  · subst i
    rw [if_pos rfl,if_pos rfl]
    have gt : j < scores a k c x := (score_iff _ (Nat.ne_of_lt cx)).mpr (.direct h.1)
    rw [Nat.min_eq_left (Nat.le_of_lt gt)]
    apply Nat.le_of_not_gt
    intro a'
    have path := (score_iff _ (Nat.ne_of_lt pc)).mp a'
    have before' := (term_high (badAtTerminalContext a h) b (Nat.le_refl j)).mp path
    exact (Nat.not_lt_of_ge cp) before'.lt
  rw [if_neg eq,if_neg eq,Nat.zero_min]
  apply Nat.le_of_not_gt
  intro lt
  have path := (score_iff _ (Nat.ne_of_lt pc)).mp lt
  let C : OrdinaryCopy.Context := ⟨level a i,⟨c,x,cx⟩⟩
  have path' : (C.row 0).Ancestor p (C.coordinates.parentCopy b c) := by
    rw [C.coordinates.parentCopy_bad _ (Nat.le_refl c)]
    exact path
  obtain ⟨v,anc,ev⟩ := (C.ancestor_parentCopy_iff cx b).mp path'
  rw [C.coordinates.parentCopy_good _ anc.lt] at ev
  have := anc.lt
  omega

theorem prior (h : BadAt a k j x c) (i b : Nat) (pc : p < c+offset c x b)
    (cy : c ≤ y) (yx : y < x) :
    score (expandedMountain a h i) p (y+offset c x b) =
    score (expandedMountain a h i) p (y+offset c x (b+1)) := by
  by_cases orig : p < c
  · rw [frozen h i b orig cy yx, frozen h i (b+1) orig cy yx]
  have cp := Nat.le_of_not_gt orig
  have cx := before h
  have pc' : p < c+offset c x (b+1) := by rw [succ_cut cx]; omega
  have eq : score (expandedMountain a h i) p (c+offset c x (b+1)) =
      score (expandedMountain a h i) p (c+offset c x b) := by
    rw [succ_cut cx,fence_score (fence h i b) cp pc (by omega) (Nat.le_refl _),
      end_seam h i b (Nat.le_refl c) cx]
    exact Nat.min_eq_left (early_bound h i b cp pc)
  rw [fence_score (fence h i b) cp pc (by omega) (by omega),
    fence_score (y := y+offset c x (b+1)) (fence h i (b+1)) cp pc' (by omega) (by omega),eq,
    within h i b (Nat.le_refl c) cy yx,within h i (b+1) (Nat.le_refl c) cy yx]
  have d := within h i b (Nat.le_refl c) (Nat.le_refl c) cx
  have lt := (score_valid (expandedMountain a h i) (c+offset c x b+1)).strict
    pc (Nat.lt_succ_self _)
  rw [d] at lt
  by_cases lo : i < k
  · rw [raised_cut _ lo] at lt
    simp only [raised,Score.branch,lo,Nat.le_refl,true_and,Nat.succ_mul]
    split <;> omega
  rw [raised_above _ (Nat.le_of_not_gt lo),raised_above _ (Nat.le_of_not_gt lo)]

/-- The final column of the prepared table is kept as an extra
endpoint until the last trim. In the second clause y may equal x. -/
structure Window (h : BadAt a k j x c) (s b : Nat) (E : Scores) : Prop where
  visible : ∀ {i p y}, i < s → p ≤ y → y < x+offset c x b →
    E i p y = score (expandedMountain a h i) p y
  last : ∀ {i p y}, i < s → c ≤ p → p ≤ y → y ≤ x →
    E i (p+offset c x b) (y+offset c x b) = raised (scores a i) c x k i b p y

variable {h : BadAt a k j x c}

theorem Window.pay (w : Window h s b E) (hk : k < s) :
    j+1 ≤ E k (c+offset c x b) (x+offset c x b) := by
  rw [w.last hk (Nat.le_refl c) (Nat.le_of_lt (before h)) (Nat.le_refl x),
      raised_above _ (Nat.le_refl k)]
  exact (score_iff _ (Nat.ne_of_lt (before h))).mpr (.direct h.1)

theorem Window.updated (w : Window h s b E) (hi : i < s)
    (cp : c ≤ p) (py : p ≤ y) (yx : y ≤ x) :
    Score.updated (E i) (c+offset c x b) (x+offset c x b) k i
      (p+offset c x b) (y+offset c x b) = raised (scores a i) c x k i (b+1) p y := by
  have cx := before h
  rw [← raised_succ h i b cp]
  simp only [Score.updated, Score.branch, w.last hi cp py yx,w.last hi (Nat.le_refl c) (Nat.le_refl c) (Nat.le_of_lt cx),
    w.last hi (Nat.le_refl c) cp (Nat.le_trans py yx),
    w.last hi (Nat.le_of_lt cx) (Nat.le_refl x) (Nat.le_refl x),
    cp,Nat.add_le_add_right cp,true_and]

theorem shift (cx : c < x) (b : Nat) (cp : c ≤ p) :
    p+offset c x (b+1) = Price.old (c+offset c x b) (x+offset c x b) (p+offset c x b) := by
  rw [Price.old_of_ge (Nat.add_le_add_right cp _)]
  have := succ_cut cx b
  omega

theorem Window.next_last (w : Window h s b E) (hi : i < s)
    (cp : c ≤ p) (py : p ≤ y) (yx : y ≤ x) :
    Score.copy (E i) (c+offset c x b) (x+offset c x b) k j i
      (p+offset c x (b+1)) (y+offset c x (b+1)) =
        raised (scores a i) c x k i (b+1) p y := by
  have cx := before h
  rw [shift cx b cp,shift cx b (Nat.le_trans cp py),
    Score.copy_old (Nat.add_lt_add_right cx _) (Nat.add_le_add_right py _)]
  exact w.updated hi cp py yx

theorem Window.next_cross (w : Window h s b E) (hi : i < s)
    (cp : c ≤ p) (px : p < x) (cy : c ≤ y) (yx : y < x) :
    Score.copy (E i) (c+offset c x b) (x+offset c x b) k j i
      (p+offset c x b) (y+offset c x (b+1)) =
        score (expandedMountain a h i) (p+offset c x b) (y+offset c x (b+1)) := by
  have cx := before h
  rw [fence_score (fence h i (b+1)) (by omega)
      (by rw [succ_cut cx]; omega) (by omega) (by omega),
    within h i (b+1) (Nat.le_refl c) cy yx,succ_cut cx,end_seam h i b cp px,
    shift cx b cy, Score.copy_cross (Nat.add_lt_add_right cx _) (Nat.add_le_add_right cp _)
      (Nat.add_lt_add_right px _) (Nat.add_le_add_right cy _),Score.seam,Score.cap,Score.cap,
    w.last hi cp (Nat.le_of_lt px) (Nat.le_refl x),
    w.last hi (Nat.le_of_lt cx) (Nat.le_refl x) (Nat.le_refl x),
    w.updated hi (Nat.le_refl c) cy (Nat.le_of_lt yx)]

theorem Window.next_prior (w : Window h s b E) (hi : i < s)
    (pc : p < c+offset c x b) (cy : c ≤ y) (yx : y < x) :
    Score.copy (E i) (c+offset c x b) (x+offset c x b) k j i p (y+offset c x (b+1)) =
      score (expandedMountain a h i) p (y+offset c x (b+1)) := by
  have cx := before h
  rw [← prior h i b pc cy yx,shift cx b cy]
  have eq := Score.copy_old (D := E i) (k := k) (j := j) (i := i)
    (Nat.add_lt_add_right cx (offset c x b))
    (show p ≤ y+offset c x b by omega)
  rw [Price.old_of_lt pc, Score.updated_frozen pc,w.visible hi (by omega) (by omega)] at eq
  exact eq

theorem Window.next (w : Window h s b E) :
    Window h s (b+1) (Scores.copy E (c+offset c x b) (x+offset c x b) k j) where
  last := fun hi cp py yx => w.next_last hi cp py yx
  visible := by
    intro i p y hi py yx
    have cx := before h
    have cut := succ_cut cx b
    unfold Scores.copy
    by_cases lt : y < x+offset c x b
    · rw [Score.copy_internal lt]
      exact w.visible hi py lt
    obtain ⟨v,cv,vx,rfl⟩ : ∃ v, c ≤ v ∧ v < x ∧ y = v+offset c x (b+1) :=
      ⟨y-offset c x (b+1),by omega,by omega,by omega⟩
    by_cases pc : p < c+offset c x b
    · exact w.next_prior hi pc cv vx
    by_cases px : p < x+offset c x b
    · obtain ⟨u,cu,ux,rfl⟩ : ∃ u, c ≤ u ∧ u < x ∧ p = u+offset c x b :=
        ⟨p-offset c x b,by omega,by omega,by omega⟩
      exact w.next_cross hi cu ux cv vx
    obtain ⟨u,cu,uv,rfl⟩ : ∃ u, c ≤ u ∧ u ≤ v ∧ p = u+offset c x (b+1) :=
      ⟨p-offset c x (b+1),by omega,by omega,by omega⟩
    exact (w.next_last hi cu uv (Nat.le_of_lt vx)).trans (within h i (b+1) cu uv vx).symm

theorem prepare (h : BadAt a k j x c) (hk : k < s)
    (init : ∀ {i p y}, i < s → p ≤ y → y ≤ x → D i p y = scores a i p y) (N : Nat) :
    ∃ E e, Scores.Prepare s (x+1) D (x+offset c x N+1) E e ∧ Window h s N E := by
  induction N with
  | zero =>
    simp only [offset,Nat.zero_mul,Nat.add_zero]
    refine ⟨D,id,.refl,?_,?_⟩
    · intro i p y hi py yx
      simp only [offset,Nat.zero_mul,Nat.add_zero] at yx
      exact (init hi py (Nat.le_of_lt yx)).trans (first h i py yx).symm
    · intro i p y hi _ py yx
      simp only [offset,Nat.zero_mul,Nat.add_zero,raised_zero]
      exact init hi py yx
  | succ b ih =>
    obtain ⟨E,e,prep,w⟩ := ih
    have step := prep.step (Nat.add_lt_add_right (before h) (offset c x b))
      (Nat.lt_succ_self _) hk (w.pay hk)
    have cx := before h
    have := succ_cut cx b
    rw [show x+offset c x b+1+(x+offset c x b-(c+offset c x b)) = x+offset c x (b+1)+1
      by omega] at step
    exact ⟨_,_,step,w.next⟩

end OneY.PairPTO.Native.Blocks
