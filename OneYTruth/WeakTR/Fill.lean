import OneYTruth.WeakTR.Projection

/-! Compute a finite prefix by complete recursion on columns, retaining every live cell. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

open Plate Reconstruction
abbrev Array2 := List (List ℕ)

def contribution (u : Plate) (T : Array2) (x r : ℕ) : ℕ :=
  (leg u r x).casesOn 0 (fun p => (T.getD p []).getD r 0)

def fill (u : Plate) (t : List ℕ) (T : Array2) : List ℕ :=
  tab (levelTop u T.length + 1) fun r =>
    val t T.length + ((List.range' r (levelTop u T.length-r)).map
      (contribution u T T.length)).sum

def table (u : Plate) (t : List ℕ) (w : ℕ) : Array2 :=
  (fun T => T ++ [fill u t T])^[w] []

def bottom (u : Plate) (t : List ℕ) : List ℕ :=
  (table u t t.length).map (fun xs => val xs 0)

variable {M : RootGeometry.RowMountain} {v : ℕ → ℕ} {u : Plate} {t : List ℕ} {w : ℕ}
def cells (M : RootGeometry.RowMountain) (v : ℕ → ℕ) (p : ℕ) :=
  tab (M.height p+1) (fun r => value M v r p)

theorem contribution_eq (h : Projects u M) (x r : ℕ) :
    contribution u (tab x (cells M v)) x r = parentValue M v r x := by
  rw [contribution,h.parent,parentValue]
  cases g : (M.row r).parent x with
  | none => rfl
  | some p =>
    change ((tab x (cells M v)).getD p []).getD r 0 = value M v r p
    rw [tab_get ((M.row r).parent_left g),cells,tab_get (Nat.lt_succ_of_le (M.parent_endpoint g))]

theorem fill_eq (h : Projects u M) (x : ℕ) (a : val t x = v x) :
    fill u t (tab x (cells M v)) = cells M v x := by
  unfold fill cells
  simp only [show ∀ (xs : ℕ → List ℕ), (tab x xs).length = x by simp [tab],h.top,a]
  apply tab_congr
  intro i l
  rw [value_eq,if_pos (Nat.le_of_lt_succ l)]
  apply congrArg (v x + ·)
  apply congrArg List.sum
  exact List.map_congr_left fun r _ => contribution_eq h x r

theorem table_eq (h : Projects u M) (a : ∀ x, x < w → val t x = v x) :
    table u t w = tab w (cells M v) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [table,Function.iterate_succ_apply']
    change table u t w ++ [fill u t (table u t w)] = _
    rw [ih (fun x l => a x (by omega)),fill_eq h _ (a w (by omega))]
    simp [tab,List.range_succ]

theorem bottom_eq (h : Projects u M) (w : ℕ) (v : ℕ → ℕ) :
    bottom u (tab w v) = tab w (value M v 0) := by
  have l : (tab w v).length = w := by simp [tab]
  rw [bottom,l,table_eq (v:=v) h (fun x a => tab_get a)]
  unfold tab
  rw [List.map_map]
  exact List.map_congr_left fun x _ => tab_get (Nat.succ_pos _)

theorem range_pr : Primrec₂ (fun a b => List.range' a b) := by
  apply Primrec₂.mk
  simp only [List.range'_eq_map_range]
  exact Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec₂.mk (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem sum_pr : Primrec (fun v : List ℕ => v.sum) := by
  apply (Primrec.list_foldl (h:=fun (_ : List ℕ) (z : ℕ × ℕ) => z.1 + z.2)
    Primrec.id (Primrec.const 0) (Primrec₂.mk
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).of_eq
  intro xs
  exact List.sum_eq_foldl_nat.symm

theorem contribution_pr {u : α → Plate} {T : α → Array2} {r x : α → ℕ}
    (a : Primrec u) (b : Primrec T) (c : Primrec x) (d : Primrec r) :
    Primrec fun z => contribution (u z) (T z) (x z) (r z) :=
  Primrec.option_casesOn (leg_pr a d c) (Primrec.const 0)
    (Primrec₂.mk (val_pr.comp ((Primrec.list_getD []).comp
      (b.comp Primrec.fst) Primrec.snd) (d.comp Primrec.fst)))

theorem fill_pr {u : α → Plate} {t : α → List ℕ} {T : α → Array2}
    (a : Primrec u) (b : Primrec t) (c : Primrec T) :
    Primrec fun z => fill (u z) (t z) (T z) := by
  have n := Primrec.list_length.comp c
  have k := top_pr.comp a n
  unfold fill
  apply primrec_tab (Primrec.succ.comp k)
  apply Primrec₂.mk
  apply Primrec.nat_add.comp ((val_pr.comp b n).comp Primrec.fst)
  apply sum_pr.comp
  apply Primrec.list_map (range_pr.comp Primrec.snd
    (Primrec.nat_sub.comp (k.comp Primrec.fst) Primrec.snd))
  have g := Primrec.fst.comp (@Primrec.fst (α × ℕ) ℕ _ _)
  exact Primrec₂.mk (contribution_pr (a.comp g) (c.comp g) (n.comp g) Primrec.snd)

theorem bottom_pr : Primrec₂ bottom := by
  apply Primrec₂.mk
  unfold bottom table
  apply Primrec.list_map
  · apply Primrec.nat_iterate (Primrec.list_length.comp Primrec.snd) (Primrec.const [])
    exact Primrec₂.mk (Primrec.list_concat.comp Primrec.snd
      (fill_pr (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec₂.mk (val_pr.comp Primrec.snd (Primrec.const 0))

#print axioms bottom_pr
#print axioms bottom_eq

end OneY.WeakTR.Chart
