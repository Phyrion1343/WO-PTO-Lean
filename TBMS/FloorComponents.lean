import TBMS.ComponentCopy
import TBMS.FloorCopy
import TBMS.NativeDecrease

/-! Stage comparison and next-height components from the actual first
copied column at index one. All other indices and all non-ONE terminals
are recovered from native prefix erasure and fixed-prefix floor descent. -/
namespace TBMS.Floor

open TBMS.Bands TBMS.Native Relation
noncomputable section

abbrev Below (r x : Expr) := ReflTransGen FiniteStep x r

structure FirstCopy (M : HeightModel) (W : Expr) (c : Column) (v : Nat) where
  first : Column
  suffix : List Column
  actual : fs (W.snoc (c.snoc v one)) 1 = some (suffix.foldl Expr.snoc (W.snoc first))
  drop : Drop M first (c.snoc v one) (span M c.entries)

structure StageFloors (M : HeightModel) (r : Expr) : Prop where
  stored : ∀ (W : Expr) (c : Column), Below r (W.snoc c) → StoredColumn M c.entries
  copied : ∀ (W : Expr) (c : Column) (v : Nat), Below r (W.snoc (c.snoc v one)) →
    Nonempty (FirstCopy M W c v)

private theorem first_path {r W : Expr} {M : HeightModel} {c : Column} {v : Nat}
    (reg : r.Regular) (old : Below r (W.snoc (c.snoc v one))) (f : FirstCopy M W c v) :
    TransGen FiniteStep (W.snoc f.first) (W.snoc (c.snoc v one)) := by
  have hreg := fs_regular _ (finitePath_regular reg old) _ f.actual
  have trimmed := finite_of_nodePath (erase_suffix_native Expr.Regular regular_progress
    (W.snoc f.first) f.suffix hreg)
  exact TransGen.tail' trimmed (.finite _ _ 1 (by simp) f.actual)

private theorem fs_cut {M : HeightModel} {h : Expr} {a : Acc FiniteStep h}
    (cuts : HeightCuts M h a) (ne : h ≠ one) (W : Expr) (c : Column) (v n : Nat) :
    fs (W.snoc (c.snoc v h)) n = some (W.snoc (refine c v (toVertical (cuts.child n)))) := by
  have ho : isOne h = false := by
    cases h with
    | nil => rfl
    | snoc p k => cases p <;> cases k <;> first | rfl | exact (ne rfl).elim
  simp [fs,ho,cuts.fs_eq,refine,replaceHeight]

private theorem cut_paths {M : HeightModel} {r W : Expr} (adm : Admissible M)
    (geom : StageFloors M r) (reg : r.Regular) {h : Expr} {a : Acc FiniteStep h}
    (cuts : HeightCuts M h a) (ne : h ≠ one) (c : Column) (v : Nat)
    (old : Below r (W.snoc (c.snoc v h))) {i j : Nat} (lt : i < j) :
    TransGen FiniteStep (W.snoc (refine c v (toVertical (cuts.child i))))
      (W.snoc (refine c v (toVertical (cuts.child j)))) := by
  let D (q : Column) := Below r (W.snoc q)
  have store : ∀ q, D q → StoredColumn M q.entries := geom.stored W
  have milestones := all_milestones adm W D store (fun _ _ ho edge => ho.head edge) (by
    intro q k ho
    obtain ⟨f⟩ := geom.copied W q k ho
    have path := first_path reg ho f
    exact ⟨f.first,path.to_reflTransGen.trans ho,path,f.drop⟩)
  have pos := (finitePath_regular reg old).2.2.2.1
  exact nested_limit_cuts adm W D store milestones cuts c v i j pos lt
    (fun n => old.head (refine_edge cuts ne W c v n))

theorem stage_nested {M : HeightModel} {r : Expr} (adm : Admissible M)
    (geom : StageFloors M r) (reg : r.Regular) (x : Expr) (old : Below r x) :
    TBMS.NestedAt FiniteStep x := by
  suffices ∀ i j, i ≤ j → ∀ a b, fs x i = some a → fs x j = some b → Below b a by
    intro a b ha hb
    obtain ⟨_,i,hi⟩ := finiteStep_iff_fs.mp ha
    obtain ⟨_,j,hj⟩ := finiteStep_iff_fs.mp hb
    rcases le_total i j with ij | ji
    · exact Or.inl (this i j ij a b hi hj)
    · exact Or.inr (this j i ji b a hj hi)
  intro i j hij a b ha hb
  rcases hij.eq_or_lt with rfl | lt
  · obtain rfl := Option.some.inj (ha.symm.trans hb)
    exact .refl
  cases x with
  | nil => obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hb; exact .refl
  | snoc W last =>
    cases last with
    | nil => obtain rfl := Option.some.inj ha; obtain rfl := Option.some.inj hb; exact .refl
    | snoc c v h =>
      by_cases ne : h = one
      · subst h
        exact finite_of_nodePath (successor_children_nested_regular lt.le ha hb
          (fs_regular _ (finitePath_regular reg old) _ hb))
      · have hm := (geom.stored _ _ old).admitted (v,h) (by simp [Column.entries])
        obtain ⟨cuts⟩ := adm.cuts h hm ne
        obtain rfl := Option.some.inj ((fs_cut cuts ne W c v i).symm.trans ha)
        obtain rfl := Option.some.inj ((fs_cut cuts ne W c v j).symm.trans hb)
        exact (cut_paths adm geom reg cuts ne c v old lt).to_reflTransGen

private theorem extends_first {W : Expr} {last : Column} {fst : Expr}
    (first : expandSuccessor W last 1 = some fst) (n : Nat) {out : Expr}
    (eqn : expandSuccessor W last (n+1) = some out) :
    ∃ cs : List Column, out = cs.foldl Expr.snoc fst := by
  induction n generalizing out with
  | zero => exact ⟨[],Option.some.inj (eqn.symm.trans first)⟩
  | succ n ih =>
    obtain ⟨prev,cs,hprev,rfl⟩ := expandSuccessor_succ_prefix eqn
    obtain ⟨ds,rfl⟩ := ih hprev
    exact ⟨ds ++ cs,(List.foldl_append ..).symm⟩

theorem stage_decreases {M : HeightModel} {r : Expr} (adm : Admissible M)
    (geom : StageFloors M r) (reg : r.Regular) {x y : Expr} (old : Below r x)
    (step : FiniteStep y x) : ExprLt y x := by
  obtain ⟨live,n,result⟩ := finiteStep_iff_fs.mp step
  cases x with
  | nil => contradiction
  | snoc W last =>
    cases last with
    | nil =>
      obtain rfl := Option.some.inj result
      exact prefix_lt_snoc _ _
    | snoc c v h =>
      by_cases eqn : h = one
      · subst h
        cases n with
        | zero => obtain rfl := expandSuccessor_zero_eq result; exact prefix_lt_snoc _ _
        | succ n =>
          obtain ⟨f⟩ := geom.copied W c v old
          obtain ⟨cs,rfl⟩ := extends_first f.actual n result
          have new := (first_path reg old f).to_reflTransGen.trans old
          rw [← List.foldl_append]
          exact lt_after_prefix W _ (columnCmp_lt_of_profiles M adm.positive _ _
            (geom.stored _ _ new) (geom.stored _ _ old) ⟨_,f.drop.before,f.drop.atRow⟩)
      · exact limit_child_decreases adm W c v ((geom.stored _ _ old).admitted (v,h)
          (by simp [Column.entries])) eqn n result

private theorem last_empty {W : Expr} (hs : SingleZero (W.snoc .nil)) : W.snoc .nil = one := by
  by_cases empty : W = .nil
  · subst W; rfl
  obtain ⟨q,hq⟩ := (single_prefix hs empty)
  have positive : 0 < W.columns.length := by simp [hq.1]
  have ⟨xs,eqn,live⟩ := hs
  have idx : xs[W.columns.length-1]? = some .nil := by
    have atEnd : (W.snoc .nil).columns[W.columns.length]? = some Column.nil := by simp [Expr.columns]
    rw [eqn] at atEnd
    cases k : W.columns.length with
    | zero => omega
    | succ k => simpa [k] using atEnd
  exact False.elim (live _ (List.mem_of_getElem? idx) rfl)

theorem stage_components {M : HeightModel} {r x : Expr} (adm : Admissible M)
    (geom : StageFloors M r) (reg : r.Regular) (old : RootMember r x) (ne : x ≠ one) :
    NativeComponentCase x := by
  cases x with
  | nil => exact ((singleZero_live old.2) rfl).elim
  | snoc W last =>
    cases last with
    | nil => exact (ne (last_empty old.2)).elim
    | snoc c v h =>
      have regular := finitePath_regular reg old.1
      by_cases ho : h = one
      · subst h; exact successor_componentCase regular old.2
      · have hm := (geom.stored _ _ old.1).admitted (v,h) (by simp [Column.entries])
        obtain ⟨cuts⟩ := adm.cuts h hm ho
        refine .nested _ (fs_cut cuts ho W c v) ?_ (fun n => cut_paths adm geom reg cuts ho c v old.1
          (Nat.lt_succ_self n))
        intro n
        apply single_snoc_live (single_prefix old.2 (fun eqn => Column.noConfusion (regular.2.1 eqn)))
        intro empty
        have hn := congrArg Column.entries empty
        rw [refine_entries] at hn
        exact cuts.nonempty n (by simpa [Column.entries] using (List.append_eq_nil_iff.mp hn).2)

/-- This stage interface uses only the geometric first drop of the original
index-one child and native storage. Rank principality, cuts, strict syntax
comparison, and nesting are conclusions. -/
theorem floorRootComponentData {M : HeightModel} {r : Expr} (adm : Admissible M)
    (geom : StageFloors M r) (regular : r.Regular) (single : SingleZero r)
    (acc : Acc FiniteStep r) : RootComponentData r :=
  regularRootComponentData regular single acc (stage_nested adm geom regular)
    (fun {_ _} => stage_decreases adm geom regular) (fun _ => stage_components adm geom regular)

end
end TBMS.Floor
