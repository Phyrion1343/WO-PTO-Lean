import TBMS.ReflectionComponents
import TBMS.NativeIsolation
import TBMS.NativeClosure

/-! Discharge the physical isolation and suffix replay requirements on the
actual regular syntax. Prefixes themselves may be arbitrary. -/
namespace TBMS.Native

open Relation

theorem append_regular_isolated (p : Expr) : IsolatedSuffix p.append Expr.Regular where
  nonempty v _ ne := by cases v with
                        | nil => contradiction
                        | snoc q c => simp
  total v h _ := fs_defined v h
  closed v h _ n _ fsEq := fs_regular v h n fsEq
  expand v h ne n := fs_append p v h ne n

theorem rank_append_regular {p x : Expr} (ha : Acc FiniteStep p) (hb : Acc FiniteStep x)
    (hx : x.Regular) :
    ∃ c : Acc FiniteStep (p.append x), c.rank = ha.rank + hb.rank :=
  rank_isolated_suffix (append_regular_isolated p) ha hb hx

private def parts (x : Expr) := x.componentsRev.map fun e => e.1.snoc e.2

private theorem parts_nonempty (x : Expr) (hx : x ≠ .nil) : parts x ≠ [] := by
  cases x with
  | nil => contradiction
  | snoc p c =>
    cases c with
    | nil => simp [parts,Expr.componentsRev]
    | snoc a v h => cases hs : p.componentsRev <;> simp [parts,Expr.componentsRev,hs]

private theorem add_to_last {x d : Expr} {rest : List Expr} (h : parts x = d :: rest)
    (c : Column) (hc : c ≠ .nil) : parts (x.snoc c) = d.snoc c :: rest := by
  cases c with
  | nil => contradiction
  | snoc a v ht =>
    cases e : x.componentsRev with
    | nil => simp [parts,e] at h
    | cons y ys =>
      obtain ⟨q,k⟩ := y
      simp only [parts,e,List.map_cons,List.cons.injEq] at h
      simp [parts,Expr.componentsRev,e,h.1,h.2]

theorem toVertical_append_regular (p x : Expr) (hx : x.Regular) :
    toVertical (p.append x) = toVertical p ++ toVertical x := by
  have join : parts (p.append x) = parts x ++ parts p := by
    induction x using Expr.rec (motive_2 := fun _ => True) with
    | nil => simp [parts,Expr.componentsRev]
    | snoc q c ih _ =>
      cases c with
      | nil => exact congrArg (one :: ·) (ih hx.1)
      | snoc a v ht =>
        have live : q ≠ .nil := fun h => Column.noConfusion (hx.2.1 h)
        cases hq : parts q with
        | nil => exact False.elim (parts_nonempty q live hq)
        | cons d rest =>
          have h : parts (p.append q) = d :: (rest ++ parts p) := by rw [ih hx.1,hq,List.cons_append]
          rw [Expr.append_snoc,add_to_last h _ (by simp),add_to_last hq _ (by simp),List.cons_append]
    | _ => intros; trivial
  have eq (y : Expr) : toVertical y = (parts y).reverse := by simp [toVertical,parts]
  rw [eq,eq,eq,join,List.reverse_append]

private theorem append_last_single {x : Expr} (hx : x.Regular) (hne : x ≠ .nil) :
    ∃ p d : Expr, d.Regular ∧ SingleZero d ∧ x = p.append d := by
  cases x with
  | nil => contradiction
  | snoc q c =>
    cases c with
    | nil => exact ⟨q,one,tower_regular 0,one_singleZero,rfl⟩
    | snoc a v ht =>
      let c := a.snoc v ht
      have qlive : q ≠ .nil := fun h => Column.noConfusion (hx.2.1 h)
      obtain ⟨p,d,reg,hs,eq⟩ := append_last_single hx.1 qlive
      have dreg : (d.snoc c).Regular := ⟨reg,fun h => False.elim (singleZero_live hs h),hx.2.2⟩
      obtain ⟨cols,hcol,nonzero⟩ := hs
      refine ⟨p,d.snoc c,dreg,⟨cols ++ [c],by simp [Expr.columns,hcol],?_⟩,congrArg (·.snoc c) eq⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact nonzero e he
      · obtain rfl := List.mem_singleton.mp he
        simp [c]
termination_by sizeOf x

theorem finitePath_regular {x r : Expr} (hr : r.Regular) (path : ReflTransGen FiniteStep x r) : x.Regular := by
  induction path with
  | refl => exact hr
  | tail _ step ih => exact ih (step_regular step hr)

theorem regular_componentSuffixSteps (r : Expr) (hr : r.Regular) : ComponentSuffixSteps r := by
  intro x hx y edge
  obtain ⟨nonempty,n,hn⟩ := finiteStep_iff_fs.mp edge
  obtain ⟨p,d,hreg,single,rfl⟩ := append_last_single (finitePath_regular hr hx) nonempty
  rw [fs_append p d hreg (singleZero_live single) n] at hn
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hn
  refine ⟨toVertical p,d,z,toVertical_append_singleZero p d single,
    .finite _ _ n (singleZero_live single) hz,?_⟩
  exact toVertical_append_regular p z (fs_regular d hreg n hz)

theorem regular_descendant_components {r x : Expr} (hr : r.Regular) (data : RootComponentData r)
    (path : ReflTransGen FiniteStep x r) : ∀ d ∈ toVertical x, RootMember r d :=
  descendant_components_reachable data (regular_componentSuffixSteps r hr) path


/-- The two structural cases that remain to be checked on actual single-zero
expressions. The regular-suffix expansion identities are discharged below. -/
inductive NativeComponentCase (x : Expr) : Prop where
  | nested (child : Nat → Expr) (hfs : ∀ n, fs x n = some (child n))
      (single : ∀ n, SingleZero (child n))
      (paths : ∀ n, TransGen FiniteStep (child n) (child (n+1)))
  | copies (d : Expr) (hd : SingleZero d)
      (hfs : ∀ n, fs x n = some (componentCopies Expr.append d (n+1)))

theorem regularRootComponentData {r : Expr} (regular : r.Regular) (single : SingleZero r)
    (acc : Acc FiniteStep r) (nested : ∀ p, ReflTransGen FiniteStep p r → TBMS.NestedAt FiniteStep p)
    (decrease : ∀ ⦃p c⦄, ReflTransGen FiniteStep p r → FiniteStep c p → ExprLt c p)
    (casesAt : ∀ x, RootMember r x → x ≠ one → NativeComponentCase x) : RootComponentData r where
  rootSingle := single
  accessible := acc
  nested := nested
  decreases := decrease
  zeroDefined x path _ := fs_defined x (finitePath_regular regular path) 0
  children x hx hne := by
    cases casesAt x hx hne with
    | nested child hfs single paths => exact .nested child hfs single paths
    | copies d hd hfs =>
      let rec emp : (y : Expr) → Expr.nil.append y = y
        | .nil => rfl
        | .snoc p c => congrArg (fun q => q.snoc c) (emp p)
      have h0 : fs x 0 = some d := by simpa [componentCopies,emp] using hfs 0
      exact .copies d hd Expr.Regular (fs_regular x (finitePath_regular regular hx.1) 0 h0) hfs
        (fun _ => append_regular_isolated _)

end TBMS.Native

