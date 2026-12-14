import OneYTruth.Gap.HistoryNameStep

/-!
# Identifying the ordinal height of the name quotient

The first candidate need not have any members. At every later stage
we can define the whole level by an equality. Objects of least birth
are used to prove that its ordinal trace lists precisely the represented
addresses. No induction over arbitrary external predicates is used.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct Levels.History Certificates Presented
attribute [local instance] indexOrder

variable {U X F J Y N : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) X}
  {P : ℕ → S.Obj → S.Obj → Prop}

structure Model (H : HeadData V) (k : ℕ) {X : Type}
    (S : Names.System (Index H k) X)
    (P : ℕ → S.Obj → S.Obj → Prop) where
  rows : Diagram S P
  head : HeadData P
  seed : ∃ x, S.stage x = beginIndex H k

namespace Model
variable (M : Model H k S P) {i j : Index H k} {x : S.Obj}
include M

theorem level_exists (i : Index H k) :
    ∃ y ∈ S.level (advance H i), Shows P y (S.level i) := by
  obtain ⟨u,s⟩ := M.seed
  rcases (begin_le H i).lt_or_eq with l|l
  · exact Presented.make M.rows (advance_gt H i) ⟨_,u,s.trans_lt l,rfl⟩
  subst i
  refine ⟨S.name u,⟨u,s.trans_lt (advance_gt H _),rfl⟩,fun z => ?_⟩
  rw [M.rows.member]
  refine ⟨fun m => s ▸ S.earlier m,?_⟩
  rintro ⟨v,p,_⟩
  exact ((begin_le H _).not_gt p).elim

noncomputable def level (i : Index H k) := (M.level_exists i).choose

theorem level_mem (i : Index H k) : M.level i ∈ S.level (advance H i) :=
  (M.level_exists i).choose_spec.1

theorem level_show (i : Index H k) : Shows P (M.level i) (S.level i) :=
  (M.level_exists i).choose_spec.2

theorem level_at (l : i < j) : Mem P (M.level i) (M.level j) :=
  (M.level_show j _).mpr (S.nested (advance_le H l) (M.level_mem i))

theorem level_born (i : Index H k) : S.Born (M.level i) i := by
  have out : M.level i ∉ S.level i :=
    fun m => Canonical.irreflexive M.head _ ((M.level_show i _).mpr m)
  obtain ⟨u,l,e⟩ := M.level_mem i
  exact ⟨⟨u,e,((index_trichotomy H _ _).mp l).eq_of_not_lt
    (fun h => out ⟨_,h,e⟩)⟩,out⟩

theorem tower : Tower P M.level (advance H) where
  nested i j l _ m := (M.level_show j _).mpr (S.nested l ((M.level_show i _).mp m))
  step i := Presented.step M.rows (advance_gt H i) (M.level_show _) (M.level_show _)

theorem continuous (i : Index H k) (s : ∀ j, j < i → advance H j < i) (x : S.Obj) :
    Mem P x (M.level i) ↔ ∃ j, j < i ∧ Mem P x (M.level j) := by
  have p : ¬∃ j, History.Next j i := by
    rintro ⟨j,l,t⟩
    exact (t _ (s _ l)).not_gt (advance_gt H _)
  exact (M.level_show _ _).trans ((S.limit i p x).trans
    (exists_congr fun j => and_congr Iff.rfl (M.level_show _ _).symm))

theorem idx_exists (i : Index H k) :
    ∃ u, Mem P u (M.level (advance H i)) ∧ Trace P (M.level i) u :=
  trace_exists (M.tower.step i) (M.level_at (advance_gt H i))

noncomputable def number (i : Index H k) := (M.idx_exists i).choose

theorem trace (i : Index H k) : Trace P (M.level i) (M.number i) :=
  (M.idx_exists i).choose_spec.2

theorem number_at (l : i < j) : Mem P (M.number i) (M.level j) :=
  M.tower.nested _ _ (advance_le H l) _ (M.idx_exists i).choose_spec.1

theorem number_born (i : Index H k) : S.Born (M.number i) i := by
  have out : M.number i ∉ S.level i := fun m =>
    (M.trace i).out M.head (M.tower.step i).tr ((M.level_show _ _).mpr m)
  obtain ⟨u,l,e⟩ := (M.level_show _ _).mp (M.number_at (advance_gt H i))
  exact ⟨⟨u,e,((index_trichotomy H _ _).mp l).eq_of_not_lt
    (fun h => out ⟨_,h,e⟩)⟩,out⟩

theorem number_inj : Function.Injective M.number := by
  intro i j e
  apply S.born_unique (M.number_born i)
  rw [e]
  exact M.number_born j

noncomputable def idx : Index H k ↪ S.Obj := ⟨M.number,M.number_inj⟩

theorem ordinal_name (o : Head.Ord P x) (b : S.Born x i) : M.idx i = x := by
  apply (M.trace i).born M.head (M.tower.step i).tr o
  · intro z m
    obtain ⟨u,rfl,rfl⟩ := b.1
    rw [M.rows.member] at m
    exact (M.level_show _ _).mpr (S.earlier m)
  exact fun m => b.2 ((M.level_show _ _).mp m)

theorem ordinal_iff (x : S.Obj) : Head.Ord P x ↔ ∃ i, M.idx i = x := by
  constructor
  · intro o
    obtain ⟨i,b⟩ := S.born_exists M.rows.least x
    exact ⟨i,M.ordinal_name o b⟩
  rintro ⟨i,rfl⟩
  exact (M.trace i).ord (M.tower.step i).tr

theorem below (i : Index H k) (x : S.Obj) :
    Mem P x (M.idx i) ↔ ∃ j, j < i ∧ M.idx j = x := by
  rw [show M.idx i = M.number i from rfl,M.trace i x,M.level_show i x]
  constructor
  · rintro ⟨m,o⟩
    obtain ⟨j,b⟩ := S.born_exists M.rows.least x
    exact ⟨j,(S.born_test b i).mp m,M.ordinal_name o b⟩
  rintro ⟨j,l,rfl⟩
  exact ⟨(S.born_test (M.number_born j) _).mpr l,(M.trace _).ord (M.tower.step _).tr⟩

theorem omega : M.idx (omegaIndex H k) = M.head.omega :=
  omega_eq M.idx M.below M.head

theorem cover_row (i : Index H k) :
    ∃ d t, Mem P d (M.level (table H i)) ∧ Mem P t (M.level (finish H i)) ∧
      Truth.RowTest P (M.level i) d t := by
  have step := M.tower.step (start H i)
  have closed := ((M.tower.space (i := start H i)
    ⟨fun x => (M.continuous _ (start_open H i) x).mp,start_open H i⟩).room M.head).closed M.head
  have w : Mem P M.head.omega (M.level (start H i)) := M.omega ▸
    M.number_at (omega_before H i)
  have a := M.level_at (before_start H i)
  obtain ⟨d,m,p⟩ := step.valuations M.head closed w a
  have r : OpenAt P M.level (advance H) (table H i) :=
    ⟨fun x => (M.continuous _ (table_open H i) x).mp,table_open H i⟩
  have up := M.tower.nested _ _ (start_lt_table H i).le
  have md := M.tower.nested _ _ (r.stays _ (start_lt_table H i)).le _ m
  obtain ⟨t,y,q⟩ := M.tower.truth M.head r (up _ w) (up _ a) md p
  exact ⟨d,t,md,M.tower.nested _ _ (advance_le H (table_lt_finish H i)) _ y,q⟩

#print axioms ordinal_iff
#print axioms below
#print axioms omega
#print axioms cover_row
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
