import TBMS.RowCarriers
import TBMS.NativePaths

/-! The next row carrier consists of the single-zero descendants of one
accessible native root. Its members carry native paths; ranks are assigned
only after accessibility. -/
namespace TBMS.Native

open Relation TBMS.Bands
open scoped Ordinal

private theorem nil_append_expr (x : Expr) : Expr.nil.append x = x := by
  cases x with
  | nil => rfl
  | snoc p c => simp [nil_append_expr p]

private def pieces (x : Expr) := x.componentsRev.map fun e => e.1.snoc e.2

private theorem pieces_snoc {v first : Expr} {rest : List Expr} (h : pieces v = first :: rest)
    (c : Column) (hc : c ≠ .nil) : pieces (v.snoc c) = first.snoc c :: rest := by
  cases c with
  | nil => contradiction
  | snoc a b d =>
    cases hr : v.componentsRev with
    | nil => simp [pieces,hr] at h
    | cons x xs =>
      rcases x with ⟨q,col⟩
      simp only [pieces,hr,List.map_cons,List.cons.injEq] at h
      simp [pieces,Expr.componentsRev,hr,h.1,h.2]

private theorem pieces_fold {v first : Expr} {rest : List Expr} (h : pieces v = first :: rest)
    (cs : List Column) (hc : ∀ c ∈ cs, c ≠ .nil) :
    pieces (cs.foldl Expr.snoc v) = (cs.foldl Expr.snoc first) :: rest := by
  induction cs generalizing v first with
  | nil => exact h
  | cons c cs ih =>
    exact ih (pieces_snoc h c (hc _ (by simp))) (fun d hd => hc _ (by simp [hd]))

theorem toVertical_append_singleZero (p x : Expr) (hs : SingleZero x) :
    toVertical (p.append x) = toVertical p ++ [x] := by
  obtain ⟨cs,hcs,live⟩ := hs
  have hzero : pieces (p.snoc .nil) = one :: pieces p := rfl
  have hx : cs.foldl Expr.snoc one = x := by
    have t := Expr.foldl_columns Expr.nil x
    simpa only [hcs,List.foldl_cons,nil_append_expr,one] using t
  have h := pieces_fold hzero cs live
  rw [hx] at h
  have hJoin : p.append x = cs.foldl Expr.snoc (p.snoc .nil) := by
    rw [← Expr.foldl_columns,hcs,List.foldl_cons]
  have he (t : Expr) : toVertical t = (pieces t).reverse := by simp [toVertical,pieces]
  rw [he,he,hJoin,h,List.reverse_cons]

theorem toVertical_singleZero {x : Expr} (hs : SingleZero x) : toVertical x = [x] := by
  simpa [nil_append_expr,toVertical,Expr.componentsRev] using toVertical_append_singleZero .nil x hs

theorem toVertical_componentCopies {d : Expr} (hs : SingleZero d) (n : Nat) :
    toVertical (componentCopies Expr.append d n) = List.replicate n d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [componentCopies,toVertical_append_singleZero _ d hs,ih,List.replicate_succ']

private theorem wordHeight_copies (M : HeightModel) (d : Expr) (n : Nat) :
    wordHeight M (List.replicate n d) = M.height d * n := by
  induction n with
  | zero => simp [wordHeight]
  | succ n ih => rw [List.replicate_succ',wordHeight_append,ih,Nat.cast_succ,mul_add,mul_one]
                 simp [wordHeight]

abbrev RootMember (r x : Expr) := ReflTransGen FiniteStep x r ∧ SingleZero x

/-- Every hypothesis is an assertion about the original root and its indexed
physical children. The successive row carrier is constructed below. -/
structure RootComponentData (r : Expr) : Prop where
  rootSingle : SingleZero r
  accessible : Acc FiniteStep r
  nested : ∀ p, ReflTransGen FiniteStep p r → TBMS.NestedAt FiniteStep p
  decreases : ∀ ⦃p c⦄, ReflTransGen FiniteStep p r → FiniteStep c p → ExprLt c p
  zeroDefined : ∀ p, ReflTransGen FiniteStep p r → p ≠ .nil → ∃ y, fs p 0 = some y
  children : ∀ p, RootMember r p → p ≠ one → ComponentChildren Expr.append SingleZero p

private theorem one_path {r : Expr} (data : RootComponentData r) : ReflTransGen FiniteStep one r := by
  obtain ⟨cs,hcs,_⟩ := data.rootSingle
  have hr : cs.foldl Expr.snoc one = r := by
    have t := Expr.foldl_columns Expr.nil r
    simpa only [hcs,List.foldl_cons,one,nil_append_expr] using t
  let D (x : Expr) := ReflTransGen FiniteStep x r
  have progress : ∀ x, D x → x ≠ .nil → ∃ y, fs x 0 = some y ∧ D y := by
    intro x hx live
    obtain ⟨y,hy⟩ := data.zeroDefined x hx live
    exact ⟨y,hy,hx.head (.finite _ _ 0 live hy)⟩
  have mem : D (cs.foldl Expr.snoc one) := hr.symm ▸ ReflTransGen.refl
  have path := erase_suffix_native D progress one cs mem
  rw [hr] at path
  exact finite_of_nodePath path

theorem rootMember_children {r x : Expr} (data : RootComponentData r)
    (hx : RootMember r x) (hne : x ≠ one) : ComponentChildren Expr.append (RootMember r) x := by
  have live := singleZero_live hx.2
  cases data.children x hx hne with
  | nested child hfs closed paths =>
    exact .nested child hfs (fun n => ⟨hx.1.head (.finite _ _ n live (hfs n)),closed n⟩) paths
  | copies d hs adm hadm hfs iso =>
    have h : fs x 0 = some d := by simpa [componentCopies,nil_append_expr] using hfs 0
    exact .copies d ⟨hx.1.head (.finite _ _ 0 live h),hs⟩ adm hadm hfs iso

private noncomputable def heightAt (x : Expr) : Ordinal := by
  classical
  exact if h : Acc FiniteStep x then h.rank else 0

private theorem heightAt_eq {x : Expr} (h : Acc FiniteStep x) : heightAt x = h.rank := dif_pos h

private theorem root_positive {r x : Expr} (data : RootComponentData r)
    (hx : RootMember r x) : 0 < heightAt x := by
  have acc := TBMS.descendant_accessible data.accessible hx.1
  obtain ⟨y,hy⟩ := data.zeroDefined x hx.1 (singleZero_live hx.2)
  rw [heightAt_eq acc]
  exact bot_le.trans_lt (acc.rank_lt_of_rel (.finite x y 0 (singleZero_live hx.2) hy))

noncomputable def nextRowModel {r : Expr} (data : RootComponentData r) : HeightModel where
  admits := RootMember r
  height := heightAt
  principal x hx := by
    have a := TBMS.descendant_accessible data.accessible hx.1
    rw [heightAt_eq a]
    exact rank_principal_of_componentChildren nil_append_expr Expr.append_nil (RootMember r)
      (fun _ hs => singleZero_live hs.2) (fun _ hs hn => rootMember_children data hs hn) a hx
  comparison x y hx hy := by
    have ax := TBMS.descendant_accessible data.accessible hx.1
    have ay := TBMS.descendant_accessible data.accessible hy.1
    have iffxy := rank_lt_iff_comparison data.accessible data.nested data.decreases hx.1 hy.1
    rw [heightAt_eq ax,heightAt_eq ay]
    cases ord : cmp x y with
    | lt => exact iffxy.mpr ord
    | eq => obtain rfl := (cmp_eq_iff _ _).mp ord; rfl
    | gt =>
      rcases TBMS.comparable_of_common_root data.accessible data.nested hx.1 hy.1 with h | h
      · rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | h
        · simp [(cmp_eq_iff _ _).mpr rfl] at ord
        · have bad := iffxy.mp (rank_lt_of_path ay h)
          simp [ExprLt,ord] at bad
      · rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | h
        · simp [(cmp_eq_iff _ _).mpr rfl] at ord
        · exact rank_lt_of_path ax h

theorem nextRow_admissible {r : Expr} (data : RootComponentData r) : Admissible (nextRowModel data) where
  one_mem := ⟨one_path data,one_singleZero⟩
  singleZero _ h := h.2
  accessible _ h := TBMS.descendant_accessible data.accessible h.1
  faithful _ h := heightAt_eq (TBMS.descendant_accessible data.accessible h.1)
  positive _ := root_positive data
  cuts x hx hne := by
    let M := nextRowModel data
    have live := singleZero_live hx.2
    let ax := TBMS.descendant_accessible data.accessible hx.1
    cases rootMember_children data hx hne with
    | nested child hfs cert paths =>
      have pieces_eq (n : Nat) : toVertical (child n) = [child n] := toVertical_singleZero (cert n).2
      have hw (n : Nat) : wordHeight M (toVertical (child n)) =
          (ax.inv (Step.finite x _ n live (hfs n) : FiniteStep (child n) x)).rank := by
        rw [pieces_eq]
        simp only [wordHeight,add_zero]
        exact heightAt_eq _
      refine ⟨⟨child,hfs,live,fun n => by simp [pieces_eq],?_,fun n => by simp [pieces_eq],hw,?_⟩⟩
      · intro n h hh
        change RootMember r h
        rw [pieces_eq,List.mem_singleton] at hh
        exact hh ▸ cert n
      · exact strictMono_nat_of_lt_succ fun n => by
          rw [hw,hw]
          exact rank_lt_of_path _ (paths n)
    | copies d hd adm hadm hfs iso =>
      let child := fun n => componentCopies Expr.append d (n+1)
      have da := TBMS.descendant_accessible data.accessible hd.1
      have pieces_eq (n : Nat) : toVertical (child n) = List.replicate (n+1) d :=
        toVertical_componentCopies hd.2 _
      have val (n : Nat) : wordHeight M (toVertical (child n)) = heightAt d * (n+1 : Nat) := by
        rw [pieces_eq,wordHeight_copies]
        rfl
      refine ⟨⟨child,hfs,live,fun n => by simp [pieces_eq],?_,?_,?_,?_⟩⟩
      · intro n h hh
        change RootMember r h
        have hh' := List.mem_replicate.mp ((pieces_eq n) ▸ hh)
        exact hh'.2 ▸ hd
      · intro n
        simp [pieces_eq]
      · intro n
        rw [val,heightAt_eq da]
        exact (rank_componentCopies Expr.append_nil da hadm iso (n+1)).choose_spec.symm
      · intro i j hij
        change wordHeight M (toVertical (child i)) < wordHeight M (toVertical (child j))
        rw [val,val]
        exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.succ_lt_succ hij)) (root_positive data hd)


/-- Every literal component of one principal child has its own concrete
path from the same root. A repeated component uses the zeroth indexed
edge to the original bad prefix. -/
theorem principalChild_components {r x y : Expr} (data : RootComponentData r)
    (hx : RootMember r x) (hy : FiniteStep y x) :
    ∀ d ∈ toVertical y, RootMember r d := by
  obtain ⟨_,n,hn⟩ := finiteStep_iff_fs.mp hy
  by_cases h : x = one
  · subst x
    have hn' : some Expr.nil = some y := hn
    obtain rfl := Option.some.inj hn'
    simp [toVertical,Expr.componentsRev]
  cases rootMember_children data hx h with
  | nested child hfs cert _ =>
    obtain rfl : y = child n := Option.some.inj (hn.symm.trans (hfs n))
    intro d hd
    rw [toVertical_singleZero (cert n).2,List.mem_singleton] at hd
    exact hd ▸ cert n
  | copies d hs _ _ hfs _ =>
    obtain rfl : y = componentCopies Expr.append d (n+1) := Option.some.inj (hn.symm.trans (hfs n))
    intro t ht
    rw [toVertical_componentCopies hs.2] at ht
    exact (List.mem_replicate.mp ht).2 ▸ hs

/-- A physical suffix step affects only the final component. Stated with a
concrete origin suffix so every old component certificate can be reused. -/
def ComponentSuffixSteps (r : Expr) : Prop :=
  ∀ p, ReflTransGen FiniteStep p r → ∀ c, FiniteStep c p →
    ∃ (before : List Expr) (last next : Expr), toVertical p = before ++ [last] ∧
      FiniteStep next last ∧ toVertical c = before ++ toVertical next

theorem descendant_components_reachable {r x : Expr} (data : RootComponentData r)
    (suffix : ComponentSuffixSteps r) (path : ReflTransGen FiniteStep x r) :
    ∀ d ∈ toVertical x, RootMember r d := by
  let cert (p : Expr) := ∀ d ∈ toVertical p, RootMember r d
  have propagate {p c : Expr} (hp : ReflTransGen FiniteStep p r) (step : FiniteStep c p)
      (all : cert p) : cert c := by
    obtain ⟨pre,last,next,hp',hs,hc⟩ := suffix p hp c step
    have hLast := all last (by simp [hp'])
    intro d hd
    rw [hc,List.mem_append] at hd
    rcases hd with hpref | hnew
    · exact all d (by rw [hp',List.mem_append]; exact Or.inl hpref)
    · exact principalChild_components data hLast hs d hnew
  have replay {x p : Expr} (history : ReflTransGen FiniteStep x p) :
      ReflTransGen FiniteStep p r → cert p → cert x := by
    induction history with
    | refl => exact fun _ h => h
    | tail _ step ih => exact fun h a => ih (h.head step) (propagate h step a)
  apply replay path .refl
  intro d hd
  rw [toVertical_singleZero data.rootSingle,List.mem_singleton] at hd
  subst d
  exact ⟨.refl,data.rootSingle⟩

end TBMS.Native

