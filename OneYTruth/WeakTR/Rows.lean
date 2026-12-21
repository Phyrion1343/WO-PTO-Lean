import OneYTruth.WeakTR.Chains

/-! A finite row stores both the numerical cells and the exact forest. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

abbrev Strip := List ℕ × Parents
def val (s : List ℕ) (i : ℕ) := s.getD i 0
def picked (f : Parents) (s : List ℕ) (c : ℕ) :=
  greatestBelow? c fun p => (chain f c).contains p &&
    (decide (0 < val s p) && decide (val s p < val s c))
def strip (f : Parents) (s : List ℕ) : Strip := (s,tab s.length (picked f s))

def initial (s : List ℕ) : Strip := strip (tab s.length ZeroY.linearParent) s
def diff (s : Strip) (c : ℕ) : ℕ :=
  (up s.2 c).casesOn 0 (fun p => val s.1 c - val s.1 p)
def next (s : Strip) : Strip := strip s.2 (tab s.1.length (diff s))
def row (s : Strip) (r : ℕ) := next^[r] s

structure Represents (s : Strip) (a : Row) (w : ℕ) : Prop where
  len : s.1.length = w
  values : ∀ c, c < w → val s.1 c = a.value c
  edges : Records s.2 a.forest w

variable {w c : ℕ} {s : Strip} {a : Row}

theorem strip_ok {f : Parents} {F : ParentForest} {v : List ℕ} {u : ℕ → ℕ}
    (l : v.length = w) (e : ∀ i, i < w → val v i = u i) (d : Records f F w) :
    Represents (strip f v) (select F u) w := by
  refine ⟨l,e,?_⟩
  intro i h
  change (tab v.length _).getD i none = restrictedParent F u i
  rw [l,tab_get h,picked,chain_eq d h,e i h,restrictedParent]
  generalize (ancestorChain F.parent i i) = xs
  generalize u i = y
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [greatestBelow?,greatestBelow?,e i (by omega),ih (by omega)]

theorem initial_ok (v : List ℕ) : Represents (initial v) (ofSequence v) v.length := by
  apply strip_ok rfl
  · intro i h
    simp [val,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  intro i h
  exact tab_get h

theorem Represents.next (d : Represents s a w) : Represents (next s) a.next w := by
  apply strip_ok _ _ d.edges
  · simp [tab,d.len]
  intro i h
  rw [val,tab_get (by rw [d.len]; exact h),diff,d.edges i h,Row.difference]
  cases e : a.forest.parent i with
  | none => rfl
  | some j =>
    simp [d.values i h,d.values j ((a.forest.parent_left e).trans h)]

theorem Represents.rows (d : Represents s a w) (r : ℕ) :
    Represents (row s r) (Numeric.rows a r) w := by
  induction r with
  | zero => exact d
  | succ r ih =>
    rw [row,Function.iterate_succ_apply']
    exact ih.next

theorem val_pr : Primrec₂ val := Primrec.list_getD 0

theorem picked_pr {f : α → Parents} {s : α → List ℕ} {c : α → ℕ}
    (u : Primrec f) (v : Primrec s) (l : Primrec c) :
    Primrec fun x => picked (f x) (s x) (c x) := by
  unfold picked
  apply greatest_pr l
  apply Primrec₂.mk
  have q := val_pr.comp (v.comp (@Primrec.fst α ℕ _ _)) Primrec.snd
  exact (Primrec.dom_bool₂ Bool.and).comp
    (contains_pr ((chain_pr.comp u l).comp Primrec.fst) Primrec.snd)
    ((Primrec.dom_bool₂ Bool.and).comp (Primrec.nat_lt.comp (Primrec.const 0) q).decide
      (Primrec.nat_lt.comp q ((val_pr.comp v l).comp Primrec.fst)).decide)

theorem strip_pr : Primrec₂ strip := by
  apply Primrec₂.mk
  refine Primrec.snd.pair (primrec_tab (Primrec.list_length.comp Primrec.snd) ?_)
  exact Primrec₂.mk (picked_pr (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    Primrec.snd)

theorem initial_pr : Primrec initial := by
  have t : Primrec ZeroY.linearParent := by
    apply (Primrec.nat_casesOn (h:=fun _ : ℕ => @some ℕ) Primrec.id (Primrec.const none)
      (Primrec₂.mk (Primrec.option_some.comp Primrec.snd))).of_eq
    intro n
    cases n <;> rfl
  exact strip_pr.comp (primrec_tab Primrec.list_length (Primrec₂.mk (t.comp Primrec.snd))) Primrec.id

theorem diff_pr : Primrec₂ diff := by
  apply Primrec₂.mk
  unfold diff
  have g := @Primrec.fst Strip ℕ _ _
  have v := Primrec.fst.comp g
  exact Primrec.option_casesOn (up_pr.comp (Primrec.snd.comp g) Primrec.snd) (Primrec.const 0)
    (Primrec₂.mk (Primrec.nat_sub.comp ((val_pr.comp v Primrec.snd).comp Primrec.fst)
      (val_pr.comp (v.comp Primrec.fst) Primrec.snd)))

theorem next_pr : Primrec next :=
  strip_pr.comp Primrec.snd (primrec_tab (Primrec.list_length.comp Primrec.fst) diff_pr)

theorem row_pr : Primrec₂ row :=
  Primrec₂.mk (Primrec.nat_iterate Primrec.snd Primrec.fst
    (Primrec₂.mk (next_pr.comp Primrec.snd)))

#print axioms Represents.rows
#print axioms row_pr

end OneY.WeakTR.Chart
