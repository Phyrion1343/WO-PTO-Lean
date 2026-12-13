import TBMS.PhysicalAccessibility
import TBMS.FloorGeometry

/-! Bootstrap the row carrier along the actual tower sequence. The local
copy invariant below is precisely the ordering of equal coefficients in
the physical (uncompressed) output of the original successor branch. -/
namespace TBMS.Geometry

open TBMS.Native TBMS.Bands Relation

def CopyStorage (M : HeightModel) : Prop :=
  ∀ {p : Expr} {c : Column} {v n : Nat} {y : Expr},
    OuterDomain M (p.snoc (c.snoc v one)) → fs (p.snoc (c.snoc v one)) n = some y →
      ∀ d ∈ y.columns, StoredColumn M d.entries

theorem copyStorage_of_ordered {M : HeightModel} (adm : Admissible M)
    (ordered : ∀ {p : Expr} {c : Column} {v : Nat}, OuterDomain M (p.snoc (c.snoc v one)) →
      ∀ (s : NativeSuccessorSpec M adm p c v) (i : Nat) (hi : i < p.columns.length-s.data.root)
        (w : Nat), (copyColumn (p.columns[s.data.root+i]'(by omega)) s.data.offset (s.cuts i) (w+1)).entries.Pairwise
          (fun a b => b.1 < a.1 ∨ b.1 = a.1 ∧ M.height b.2 ≤ M.height a.2)) : CopyStorage M := by
  intro p c v n y dom step d hd
  have phys := dom.physical
  have post := (physical_copy adm phys step).1
  refine ⟨post.admitted d hd,post.regular.positive d hd,?_⟩
  obtain ⟨s⟩ := native_successor_spec M adm p c v phys.admitted (phys.agreement adm) phys.unit
  obtain ⟨z,hz,cols⟩ := assembledBlocks p s.data s.cuts s.nonempty (fun _ hi => (s.cut_spec _ hi).1) n
  have same : z = y := by
    change expandSuccessor p (c.snoc v one) n = some y at step
    simpa [expandSuccessor,s.input,hz] using step
  subst z
  rw [cols] at hd
  rcases List.mem_append.mp hd with prior | added
  · exact (dom.storage _ (List.mem_append_left _ prior)).ordered
  obtain ⟨w,_,member⟩ := List.mem_flatMap.mp added
  obtain ⟨i,hi,eqn⟩ := List.mem_iff_getElem.mp member
  rw [List.getElem_mapIdx,List.getElem_drop] at eqn
  exact eqn ▸ ordered dom s i (by simpa using hi) w

theorem OuterDomain.step {M : HeightModel} (adm : Admissible M) (copies : CopyStorage M)
    {x y : Expr} (src : OuterDomain M x) (edge : FiniteStep y x) : OuterDomain M y := by
  obtain ⟨live,n,hy⟩ := finiteStep_iff_fs.mp edge
  have physical := (physical_step adm src.physical live hy).1
  refine ⟨physical.regular,?_,physical.unit⟩
  cases x with
  | nil => contradiction
  | snoc p last =>
    cases last with
    | nil =>
      have eqn : p = y := Option.some.inj hy
      subst y
      exact fun d hd => src.storage d (List.mem_append_left _ hd)
    | snoc c v h =>
      by_cases eqn : h = one
      · subst h; exact copies src hy
      have flag : isOne h = false := by
        cases h with
        | nil => rfl
        | snoc q d => cases q <;> cases d <;> first | rfl | exact (eqn rfl).elim
      have mem : c.snoc v h ∈ (p.snoc (c.snoc v h)).columns := by simp [Expr.columns]
      have st := src.storage _ mem
      obtain ⟨b,rfl,_,keeps⟩ := actual_limit_child M adm p c v h flag st.admitted st.positive n hy
      intro d hd
      rcases List.mem_append.mp hd with hm | last
      · exact src.storage d (List.mem_append_left _ hm)
      · exact List.mem_singleton.mp last ▸ keeps st

theorem OuterDomain.descendant {M : HeightModel} (adm : Admissible M) (copies : CopyStorage M)
    {x r : Expr} (root : OuterDomain M r) (path : ReflTransGen FiniteStep x r) : OuterDomain M x := by
  induction path with
  | refl => exact root
  | tail _ edge ih => exact ih (root.step adm copies edge)

theorem liftHeight_single (h : Expr) : SingleZero (liftHeight h) :=
  ⟨[Column.snoc .nil 1 h],rfl,by simp⟩

theorem root_of_lift {M : HeightModel} (adm : Admissible M) {h : Expr} (height : M.admits h)
    (regular : h.Regular) (copies : CopyStorage M) : RootComponentData (liftHeight h) := by
  have typed := liftHeight_mem M adm height regular
  exact TBMS.Floor.rootData_of_outerDomain adm (fun _ path => typed.descendant adm copies path)
    (liftHeight_single h) (typed.physical.accessible adm)

theorem stages_of_copyStorage (copies : ∀ M, Admissible M → CopyStorage M) : ∀ n, StageOrder n := by
  have data : ∀ k, RootComponentData (tower (k+1)) := by
    intro k
    induction k with
    | zero =>
      exact root_of_lift oneRow_admissible oneRow_admissible.one_mem
        (tower_regular 0) (copies _ oneRow_admissible)
    | succ k ih =>
      have adm := nextRow_admissible ih
      exact root_of_lift adm (show (nextRowModel ih).admits (tower (k+1)) from ⟨.refl,ih.rootSingle⟩)
        (tower_regular _) (copies _ adm)
  intro n
  cases n with
  | zero => exact stageOrder_zero
  | succ k =>
    refine ⟨(data k).accessible,(data k).nested,?_⟩
    intro p c h edge
    exact (data k).decreases h edge

end TBMS.Geometry
