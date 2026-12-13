import TBMS.BandsArithmetic
import TBMS.ReflectionRanks

/-! Admissible source heights. Every ordinal used as a height is the rank of
an accessible native expression. Cut data refer to the literal components of
the indexed native child. Cofinality is derived from the rank recurrence. -/
namespace TBMS.Native

open TBMS.Bands Relation
open scoped Ordinal

def SingleZero (x : Expr) : Prop :=
  ∃ cs : List Column, x.columns = .nil :: cs ∧ ∀ c ∈ cs, c ≠ .nil

theorem one_singleZero : SingleZero one := ⟨[], rfl, by simp⟩

theorem singleZero_live {x : Expr} (hs : SingleZero x) : x ≠ .nil := by
  rintro rfl
  obtain ⟨_, eqn, _⟩ := hs
  cases eqn

structure HeightCuts (M : HeightModel) (x : Expr) (acc : Acc FiniteStep x) where
  child : Nat → Expr
  fs_eq : ∀ n, fs x n = some (child n)
  live : x ≠ .nil
  nonempty : ∀ n, toVertical (child n) ≠ []
  certified : ∀ n h, h ∈ toVertical (child n) → M.admits h
  canonical : ∀ n, (toVertical (child n)).Pairwise (fun a b => M.height b ≤ M.height a)
  rank_eq : ∀ n, wordHeight M (toVertical (child n)) =
    (acc.inv (Step.finite _ _ n live (fs_eq n) : FiniteStep (child n) x)).rank
  strict : StrictMono (fun n => wordHeight M (toVertical (child n)))

structure Admissible (M : HeightModel) : Prop where
  one_mem : M.admits one
  singleZero : ∀ h, M.admits h → SingleZero h
  accessible : ∀ h, M.admits h → Acc FiniteStep h
  faithful : ∀ h (hh : M.admits h), M.height h = (accessible h hh).rank
  positive : ∀ h, M.admits h → 0 < M.height h
  cuts : ∀ h (hh : M.admits h), h ≠ one → Nonempty (HeightCuts M h (accessible h hh))

theorem cut_below {M : HeightModel} {x : Expr} {ha : Acc FiniteStep x}
    (c : HeightCuts M x ha) (n : Nat) : wordHeight M (toVertical (c.child n)) < ha.rank := by
  rw [c.rank_eq]
  exact ha.rank_lt_of_rel (Step.finite _ _ n c.live (c.fs_eq n) : FiniteStep (c.child n) x)

theorem cuts_cofinal {M : HeightModel} {x : Expr} {ha : Acc FiniteStep x}
    (c : HeightCuts M x ha) {δ : Ordinal} (h : δ < ha.rank) :
    ∃ n, δ < wordHeight M (toVertical (c.child n)) := by
  rw [rank_indexed ha c.live c.child c.fs_eq, Ordinal.lt_iSup_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n+1, lt_of_le_of_lt ?_ (c.strict (Nat.lt_succ_self n))⟩
  change δ ≤ wordHeight M (toVertical (c.child n))
  rw [c.rank_eq]
  exact Order.lt_succ_iff.mp hn

theorem oneRow_admissible : Admissible oneRowModel where
  one_mem := rfl
  singleZero := fun _ h => h ▸ one_singleZero
  accessible := by rintro _ rfl; exact stageOrder_zero.accessible
  faithful := by rintro _ rfl; exact (rank_one _).symm
  positive := fun _ _ => zero_lt_one
  cuts := by intro x hx ne; exact (ne hx).elim

theorem toVertical_zeros (n : Nat) : toVertical (zeros n) = List.replicate n one := by
  have rev (k : Nat) : (zeros k).componentsRev =
      List.replicate k (Expr.nil, Column.nil) := by
    induction k with
    | zero => rfl
    | succ k ih => simp [zeros, Expr.componentsRev, ih, List.replicate_succ]
  simp [toVertical, rev, one]

/-- The exact child of F₂ at every index is an ordinary finite row seed. -/
def finiteSeed (h : Nat) : Expr :=
  .snoc one (Column.ofEntries (List.replicate h (1, one)))

theorem fs_tower_two (n : Nat) : fs (tower 2) n = some (finiteSeed (n+1)) := by
  change (fs (tower 1) n).map (replaceHeight one .nil 1) = _
  simp only [fs_tower_one, Option.map_some, replaceHeight, toVertical_zeros]
  congr 2
  unfold Column.ofEntries
  have eq : ∀ (k : Nat) (c : Column),
      (List.replicate k one).foldl (fun acc h => Column.snoc acc 1 h) c =
      (List.replicate k (1,one)).foldl (fun acc (e : Entry) => Column.snoc acc e.1 e.2) c := by
    intro k
    induction k with
    | zero => intro c; rfl
    | succ k ih => intro c; simpa only [List.replicate_succ, List.foldl_cons] using ih (c.snoc 1 one)
  exact eq _ _

theorem tower_two_acc_iff_seeds :
    Acc FiniteStep (tower 2) ↔ ∀ n, Acc FiniteStep (finiteSeed (n+1)) := by
  constructor
  · exact fun h n => h.inv (.finite _ _ n (tower_nonempty _) (fs_tower_two n))
  · intro all
    constructor
    intro c step
    obtain ⟨_, n, eqn⟩ := finiteStep_iff_fs.mp step
    rw [fs_tower_two] at eqn
    exact Option.some.inj eqn ▸ all n

theorem rank_zeros (n : Nat) (h : Acc FiniteStep (zeros n)) : h.rank = n := by
  induction n with
  | zero => exact rank_nil h
  | succ n ih =>
    rw [rank_indexed h (by simp [zeros]) (fun _ => zeros n) (fun _ => rfl)]
    simp [ih, Order.succ_eq_add_one]

theorem rank_tower_one (h : Acc FiniteStep (tower 1)) : h.rank = ω := by
  rw [rank_indexed h (tower_nonempty _) (fun n => zeros (n+1)) fs_tower_one]
  simp only [rank_zeros, Order.succ_eq_add_one, ← Nat.cast_add_one]
  apply le_antisymm
  · exact Ordinal.iSup_le (fun n => (Ordinal.natCast_lt_omega0 _).le)
  · refine Ordinal.omega0_le.mpr fun n => le_trans ?_ (Ordinal.le_iSup _ n)
    exact_mod_cast (show n ≤ n+1+1 by omega)

/-- The first two distinct generated principal heights. -/
noncomputable def firstLimitModel : HeightModel where
  admits x := x = one ∨ x = tower 1
  height x := if x = one then 1 else ω
  principal x _ := by
    split
    · exact Ordinal.isPrincipal_add_one
    · exact Ordinal.isPrincipal_add_omega0
  comparison := by
    have ne : tower 1 ≠ one := by decide
    rintro x y (rfl | rfl) (rfl | rfl)
    · rfl
    · change (if one = one then 1 else ω) < (if tower 1 = one then 1 else ω)
      simp [ne]
    · change (if one = one then 1 else ω) < (if tower 1 = one then 1 else ω)
      simp [ne]
    · rfl

private theorem firstLimitWord (k : Nat) :
    wordHeight firstLimitModel (List.replicate k one) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, wordHeight, ih]
    change (1 : Ordinal) + k = ((k+1 : Nat) : Ordinal)
    rw [Nat.add_comm k 1, Nat.cast_add, Nat.cast_one]

theorem firstLimit_admissible : Admissible firstLimitModel where
  one_mem := .inl rfl
  singleZero := by
    rintro x (rfl | rfl)
    · exact one_singleZero
    · exact ⟨[.snoc .nil 1 one], rfl, by simp⟩
  accessible := by
    rintro x (rfl | rfl)
    · exact stageOrder_zero.accessible
    · exact stageOrder_one.accessible
  faithful := by
    rintro x (rfl | rfl)
    · exact (rank_one _).symm
    · exact (rank_tower_one _).symm
  positive := by
    rintro x (rfl | rfl)
    · exact zero_lt_one
    · exact Ordinal.omega0_pos
  cuts := by
    rintro x (rfl | rfl) hn
    · exact (hn rfl).elim
    refine ⟨{ child := fun n => zeros (n+1), fs_eq := fs_tower_one, live := tower_nonempty _
              nonempty := ?_, certified := ?_, canonical := ?_, rank_eq := ?_, strict := ?_ }⟩
    · simp [toVertical_zeros, List.replicate_succ]
    · intro n h hh
      rw [toVertical_zeros] at hh
      exact Or.inl (List.eq_of_mem_replicate hh)
    · intro n
      simp [toVertical_zeros, List.pairwise_replicate]
    · intro n
      rw [toVertical_zeros, firstLimitWord, rank_zeros]
    · intro n m h
      simp only [toVertical_zeros, firstLimitWord]
      exact Nat.cast_lt.mpr (Nat.succ_lt_succ h)

end TBMS.Native
