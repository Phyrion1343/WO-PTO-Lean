import TBMS.ClipGeometry
import TBMS.FloorLimit

namespace TBMS.Geometry
open TBMS.Bands TBMS.Native YesMetaZFC.BMS
noncomputable section

private theorem height_le_word {M : HeightModel} {x : Expr} {hs : Vertical}
    (hx : x ∈ hs) : M.height x ≤ wordHeight M hs := by
  induction hs with
  | nil => simp at hx
  | cons h hs ih =>
    rcases List.mem_cons.mp hx with rfl | prev
    · exact le_self_add
    · exact (ih prev).trans le_add_self

private theorem refine_admitted (M : HeightModel) (c : Column) (v : Nat) (hs : Vertical)
    (had : Admitted M c.entries) (cert : ∀ h ∈ hs, M.admits h) :
    Admitted M (TBMS.Floor.refine c v hs).entries := by
  intro e he
  rw [TBMS.Floor.refine_entries] at he
  rcases List.mem_append.mp he with before | added
  · exact had e before
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp added
    exact cert h hh

private theorem refine_positive (c : Column) (v : Nat) (hs : Vertical)
    (h : ∀ e ∈ c.entries, 0 < e.1) (hv : 0 < v) :
    ∀ e ∈ (TBMS.Floor.refine c v hs).entries, 0 < e.1 := by
  intro e he
  rw [TBMS.Floor.refine_entries] at he
  rcases List.mem_append.mp he with before | added
  · exact h e before
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp added
    exact hv

theorem refine_stored (M : HeightModel) (c : Column) (v : Nat) (h : Expr) (hs : Vertical)
    (old : StoredColumn M (c.snoc v h).entries) (cert : ∀ t ∈ hs, M.admits t)
    (ordered : hs.Pairwise (fun a b => M.height b ≤ M.height a))
    (shorter : wordHeight M hs < M.height h) : StoredColumn M (TBMS.Floor.refine c v hs).entries := by
  have ⟨oldOrder,_,boundary⟩ := List.pairwise_append.mp old.ordered
  refine ⟨refine_admitted M c v hs (fun e he => old.admitted e (List.mem_append_left _ he)) cert,
    refine_positive c v hs (fun e he => old.positive e (List.mem_append_left _ he))
      (old.positive (v,h) (by simp [Column.entries])),?_⟩
  rw [TBMS.Floor.refine_entries, List.pairwise_append]
  refine ⟨oldOrder, ?_, ?_⟩
  · simpa [List.pairwise_map] using ordered
  · intro a ha b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    rcases boundary a ha (v,h) (.head _) with smaller | eq
    · exact .inl smaller
    · exact .inr ⟨eq.1, (height_le_word ht).trans (shorter.le.trans eq.2)⟩

private theorem refine_shorter (M : HeightModel) (c : Column) (v : Nat) (h : Expr) (hs : Vertical)
    (oldAd : Admitted M (c.snoc v h).entries) (oldPos : ∀ e ∈ (c.snoc v h).entries, 0 < e.1)
    (cert : ∀ t ∈ hs, M.admits t) (shorter : wordHeight M hs < M.height h) :
    ShorterColumn M (c.snoc v h) (TBMS.Floor.refine c v hs) := by
  have newA := refine_admitted M c v hs (fun e he => oldAd e (List.mem_append_left _ he)) cert
  have newP := refine_positive c v hs (fun e he => oldPos e (List.mem_append_left _ he))
    (oldPos (v,h) (by simp [Column.entries]))
  have height (ts : Vertical) (ad : Admitted M (TBMS.Floor.refine c v ts).entries) :
      physicalHeight M (TBMS.Floor.refine c v ts) = TBMS.Floor.span M c.entries + wordHeight M ts :=
    (physicalHeight_eq_sum M _ ad).trans (TBMS.Floor.span_refine M c v ts)
  have drop := TBMS.Floor.drop_refine (M := M) (c := c) (v := v) (lo := hs) (hi := [h])
    (oldPos (v,h) (by simp [Column.entries])) (by simpa [wordHeight] using shorter)
  exact ⟨newA,newP,
    by change physicalHeight M (TBMS.Floor.refine c v hs) < physicalHeight M (TBMS.Floor.refine c v [h])
       rw [height hs newA, height [h] oldAd]
       exact add_lt_add_right (by simpa [wordHeight] using shorter) _,
    fun t ht => drop.before t ((height hs newA) ▸ ht)⟩

private theorem one_false_ne {h : Expr} (f : isOne h = false) : h ≠ one := by
  rintro rfl; contradiction

/-- Actual native non-ONE refinement needs admission and positivity only.
On a common grid its output is exactly a clip of the old last column. -/
theorem actual_limit_child (M : HeightModel) (adm : Admissible M) (p : Expr) (c : Column)
    (v : Nat) (h : Expr) (f : isOne h = false) (oldAd : Admitted M (c.snoc v h).entries)
    (oldPos : ∀ e ∈ (c.snoc v h).entries, 0 < e.1) (n : Nat) {y : Expr}
    (out : fs (p.snoc (c.snoc v h)) n = some y) :
    ∃ b, y = p.snoc b ∧ ShorterColumn M (c.snoc v h) b ∧
      (StoredColumn M (c.snoc v h).entries → StoredColumn M b.entries) := by
  have cert := oldAd (v,h) (by simp [Column.entries])
  obtain ⟨cuts⟩ := adm.cuts h cert (one_false_ne f)
  let hs := toVertical (cuts.child n)
  have step : replaceHeight p c v (cuts.child n) = y := by simpa [fs,f,cuts.fs_eq] using out
  have smaller : wordHeight M hs < M.height h := (adm.faithful h cert).symm ▸ cut_below cuts n
  exact ⟨TBMS.Floor.refine c v hs, step.symm,
    refine_shorter M c v h hs oldAd oldPos (cuts.certified n) smaller,
    fun stored => refine_stored M c v h hs stored (cuts.certified n) (cuts.canonical n) smaller⟩

theorem limit_shape (M : HeightModel) (adm : Admissible M) (p : Expr) (c : Column)
    (v : Nat) (h : Expr) (f : isOne h = false)
    (reg : (p.snoc (c.snoc v h)).Regular)
    (heads : ∀ d ∈ (p.snoc (c.snoc v h)).columns, Admitted M d.entries)
    (unit : ∀ j, UnitRow (matrixOf M (p.snoc (c.snoc v h))) j)
    (n : Nat) {y : Expr} (out : fs (p.snoc (c.snoc v h)) n = some y) :
    y.Regular ∧ (∀ d ∈ y.columns, Admitted M d.entries) ∧
      (∀ j, UnitRow (matrixOf M y) j) ∧ heightBound M y ≤ heightBound M (p.snoc (c.snoc v h)) := by
  have mem : c.snoc v h ∈ (p.snoc (c.snoc v h)).columns := by simp [Expr.columns]
  obtain ⟨d,rfl,short,_⟩ := actual_limit_child M adm p c v h f
    (heads _ mem) (reg.positive _ mem) n out
  exact ⟨fs_regular _ reg n out,short.newHeads p heads,short.units p heads reg.positive unit,short.bound p⟩

theorem limit_transition (M : HeightModel) (adm : Admissible M) (p : Expr) (c : Column)
    (v : Nat) (h : Expr) (f : isOne h = false)
    (heads : ∀ d ∈ (p.snoc (c.snoc v h)).columns, Admitted M d.entries)
    (pos : PositiveColumns (p.snoc (c.snoc v h)).columns)
    (n : Nat) {y : Expr} (out : fs (p.snoc (c.snoc v h)) n = some y)
    (Θ : Ordinal) (bound : heightBound M (p.snoc (c.snoc v h)) ≤ Θ) :
    ∃ (live : y ≠ .nil) (small : heightBound M y ≤ Θ),
      TBMS.BandTransition (encode M y live Θ small) (encode M (p.snoc (c.snoc v h)) (by simp) Θ bound) := by
  have mem : c.snoc v h ∈ (p.snoc (c.snoc v h)).columns := by simp [Expr.columns]
  obtain ⟨d,rfl,short,_⟩ := actual_limit_child M adm p c v h f (heads _ mem) (pos _ mem) n out
  exact ⟨by simp,(short.bound p).trans bound,short.transition p heads pos Θ bound⟩

theorem limit_outerDomain (M : HeightModel) (adm : Admissible M) (p : Expr) (c : Column)
    (v : Nat) (h : Expr) (f : isOne h = false) (old : OuterDomain M (p.snoc (c.snoc v h)))
    (n : Nat) {y : Expr} (out : fs (p.snoc (c.snoc v h)) n = some y) :
    OuterDomain M y := by
  have mem : c.snoc v h ∈ (p.snoc (c.snoc v h)).columns := by simp [Expr.columns]
  have stored := old.storage _ mem
  obtain ⟨d,rfl,short,update⟩ := actual_limit_child M adm p c v h f stored.admitted stored.positive n out
  refine ⟨fs_regular _ old.regular n out,?_,
    short.units p (fun q hq => (old.storage q hq).admitted) old.regular.positive old.unit⟩
  intro q hq
  rcases List.mem_append.mp hq with prior | final
  · exact old.storage _ (List.mem_append_left _ prior)
  · exact List.mem_singleton.mp final ▸ update stored

end
end TBMS.Geometry
