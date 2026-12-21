import OneYTruth.WeakTR.Rows

/-! The extraction pass computes pseudo-parents before selecting smaller top values. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

variable {w c : ℕ} {s : Strip} {a : Row}

def peak (s : Strip) (c : ℕ) :=
  (greatestBelow? (val s.1 c) fun r => decide (0 < val (row s r).1 c)).getD 0
def tip (s : Strip) (c : ℕ) := val (row s (peak s c)).1 c

def pseudo (s : Strip) (c : ℕ) :=
  if peak s c = 0 then none else greatestBelow? c fun p =>
    (chain (row s (peak s c-1)).2 c).contains p &&
    decide (peak s p = peak s c ∨ peak s p + 1 = peak s c)

def takeTops (s : Strip) : Strip := strip (tab s.1.length (pseudo s)) (tab s.1.length (tip s))
def layer (v : List ℕ) (k : ℕ) := takeTops^[k] (initial v)

theorem Represents.peak (d : Represents s a w) (l : c < w) :
    Chart.peak s c = height a c := by
  unfold Chart.peak height topSearch
  have eq (r) := (d.rows r).values c l
  simp only [d.values c l,eq]

theorem Represents.tip (d : Represents s a w) (l : c < w) :
    Chart.tip s c = topValue a c := by
  rw [Chart.tip,d.peak l]
  exact (d.rows _).values c l

theorem below_eq {p q : ℕ → Bool} (h : ∀ i, i < c → p i = q i) :
    greatestBelow? c p = greatestBelow? c q := by
  induction c with
  | zero => rfl
  | succ j ih =>
    rw [greatestBelow?,greatestBelow?,h j (by omega),ih (fun i a => h i (by omega))]

theorem Represents.pseudo (d : Represents s a w) (pos : ∀ j, 0 < a.value j) (l : c < w) :
    Chart.pseudo s c = Pseudo.parent (mountain a pos) c := by
  rw [Chart.pseudo,d.peak l,Pseudo.parent]
  change (if height a c = 0 then _ else _) = (if height a c = 0 then _ else _)
  split
  · rfl
  apply below_eq
  intro i u
  rw [chain_eq (d.rows _).edges l,d.peak (u.trans l)]
  rfl

theorem Represents.tops (d : Represents s a w) (pos : ∀ j, 0 < a.value j) :
    Represents (takeTops s) (Numeric.extract a pos) w := by
  apply strip_ok (F:=Pseudo.forest (mountain a pos)) (u:=topValue a)
  · simp [tab,d.len]
  · intro i l
    rw [val,tab_get (d.len.symm ▸ l)]
    exact d.tip l
  intro i l
  rw [up,tab_get (d.len.symm ▸ l)]
  exact d.pseudo pos l

theorem layer_ok (t : ZeroY.Expr) (k : ℕ) :
    Represents (layer t.values k) (layers (word t) k).row t.values.length := by
  induction k with
  | zero => exact initial_ok _
  | succ k ih =>
    rw [layer,Function.iterate_succ_apply']
    exact ih.tops (layers (word t) k).positive

theorem peak_pr : Primrec₂ peak := by
  apply Primrec₂.mk
  unfold peak
  refine Primrec.option_getD.comp (greatest_pr
    (val_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) ?_) (Primrec.const 0)
  exact Primrec₂.mk (Primrec.nat_lt.comp (Primrec.const 0)
    (val_pr.comp (Primrec.fst.comp (row_pr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (Primrec.snd.comp Primrec.fst))).decide

theorem tip_pr : Primrec₂ tip :=
  Primrec₂.mk (val_pr.comp (Primrec.fst.comp (row_pr.comp Primrec.fst
    (peak_pr.comp Primrec.fst Primrec.snd))) Primrec.snd)

theorem pseudo_pr : Primrec₂ pseudo := by
  apply Primrec₂.mk
  unfold pseudo
  have t := peak_pr.comp (@Primrec.fst Strip ℕ _ _) Primrec.snd
  have r := row_pr.comp Primrec.fst (Primrec.nat_sub.comp t (Primrec.const 1))
  refine Primrec.ite (Primrec.eq.comp t (Primrec.const 0)) (Primrec.const none)
    (greatest_pr Primrec.snd ?_)
  apply Primrec₂.mk
  have k := peak_pr.comp (Primrec.fst.comp (@Primrec.fst (Strip × ℕ) ℕ _ _)) Primrec.snd
  exact (Primrec.dom_bool₂ Bool.and).comp
    (contains_pr ((chain_pr.comp (Primrec.snd.comp r) Primrec.snd).comp Primrec.fst) Primrec.snd)
    ((Primrec.eq.comp k (t.comp Primrec.fst)).or
      (Primrec.eq.comp (Primrec.succ.comp k) (t.comp Primrec.fst))).decide

theorem tops_pr : Primrec takeTops :=
  strip_pr.comp (primrec_tab (Primrec.list_length.comp Primrec.fst) pseudo_pr)
    (primrec_tab (Primrec.list_length.comp Primrec.fst) tip_pr)

theorem layer_pr : Primrec₂ layer :=
  Primrec₂.mk (Primrec.nat_iterate Primrec.snd (initial_pr.comp Primrec.fst)
    (Primrec₂.mk (tops_pr.comp Primrec.snd)))

#print axioms layer_ok
#print axioms layer_pr

end OneY.WeakTR.Chart
