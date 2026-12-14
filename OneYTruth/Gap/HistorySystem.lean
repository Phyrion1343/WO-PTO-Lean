import OneYTruth.Gap.HistoryClock

/-!
# The budget of the §9.2 history in address coordinates

The index type is computed in the source head. Its images in the
target are ordinary sets. We use just the address presentation of the
ordinals, increasing levels, continuity, and local successor equations.
No graph of the background hierarchy is used in the target.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct Levels.History
attribute [local instance] indexOrder

variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {G : HeadData T} {k : ℕ}

structure System (H : HeadData V) (G : HeadData T) (k : ℕ) where
  idx : Index H k ↪ W
  level : Index H k → W
  below : ∀ i z, Mem T z (idx i) ↔ ∃ j, j < i ∧ idx j = z
  omegaEq : idx (omegaIndex H k) = G.omega
  tower : Tower T level (advance H)
  continuous : ∀ i, (∀ j, j < i → advance H j < i) →
    ∀ x, Mem T x (level i) ↔ ∃ j, j < i ∧ Mem T x (level j)
  ord_at : ∀ i j, i < j → Mem T (idx i) (level j)
  level_at : ∀ i j, i < j → Mem T (level i) (level j)
  defn : ∀ i d t, Truth.RowTest T (level i) d t →
    Levels.Def T (Truth.tests T) (level (advance H i)) (level i) d t

namespace System
variable (B : System H G k) {i j : Index H k} {x : W}

noncomputable def coord (x : W) : Index H k := by
  letI : Nonempty (Index H k) := ⟨beginIndex H k⟩
  exact Function.invFun B.idx x

noncomputable def L (x : W) := B.level (B.coord x)

@[simp] theorem coord_idx (i : Index H k) : B.coord (B.idx i) = i := by
  letI : Nonempty (Index H k) := ⟨beginIndex H k⟩
  exact Function.leftInverse_invFun B.idx.injective i

@[simp] theorem L_idx (i : Index H k) : B.L (B.idx i) = B.level i := by simp [L]

theorem idx_mem : Mem T (B.idx j) (B.idx i) ↔ j < i := by
  rw [B.below]
  simp

theorem trans (i : Index H k) : Head.Trans T (B.idx i) := by
  intro y m z r
  obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
  obtain ⟨q,t,rfl⟩ := (B.below _ _).mp r
  exact B.idx_mem.mpr (t.trans l)

theorem ord (i : Index H k) : Head.Ord T (B.idx i) := by
  refine ⟨B.trans _,?_⟩
  intro y h
  obtain ⟨j,_,rfl⟩ := (B.below _ _).mp h
  exact B.trans _

theorem before_iff : Levels.Before T x (B.idx i) ↔
    ∃ j, x = B.idx j ∧ advance H j = i := by
  constructor
  · intro h
    obtain ⟨j,l,rfl⟩ := (B.below _ _).mp h.1
    refine ⟨_,rfl,(advance_le H l).eq_of_not_lt ?_⟩
    intro m
    have t := advance_gt H j
    rcases h.2 _ (B.idx_mem.mpr m) with r|r
    · exact t.asymm (B.idx_mem.mp r)
    exact t.ne (B.idx.injective r).symm
  rintro ⟨j,rfl,rfl⟩
  refine ⟨B.idx_mem.mpr (advance_gt H j),?_⟩
  intro u m
  obtain ⟨y,l,rfl⟩ := (B.below _ _).mp m
  exact ((index_trichotomy H _ _).mp l).lt_or_eq.imp B.idx_mem.mpr (congrArg B.idx)

theorem stays (h : ¬∃ z, Levels.Before T z (B.idx i)) :
    ∀ j, j < i → advance H j < i := by
  intro j l
  exact (advance_le H l).lt_of_ne fun e => h ⟨_,B.before_iff.mpr ⟨j,rfl,e⟩⟩

theorem equation (i : Index H k) : Equation T B.L (B.idx i) := by
  constructor
  · intro v z m
    rw [B.L_idx] at m
    have no : ∀ j, j < i → False := fun _ l => v _ (B.idx_mem.mpr l)
    obtain ⟨j,l,_⟩ := (B.continuous i (fun j h => (no j h).elim) _).mp m
    exact no j l
  · intro h x
    rw [B.L_idx,B.continuous i (B.stays h.2)]
    constructor
    · rintro ⟨j,l,m⟩
      exact ⟨_,B.idx_mem.mpr l,by rwa [B.L_idx]⟩
    rintro ⟨z,m,p⟩
    obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
    exact ⟨_,l,by rwa [B.L_idx] at p⟩
  intro z h d t r
  obtain ⟨j,rfl,rfl⟩ := B.before_iff.mp h
  rw [B.L_idx] at r
  rw [B.L_idx,B.L_idx]
  exact B.defn _ _ _ r

theorem openAt (i : Index H k) (h : ∀ j, j < i → advance H j < i) :
    OpenAt T B.level (advance H) i := ⟨fun x => (B.continuous _ h x).mp,h⟩

theorem plan : Plan G B.level (advance H) (Set.range B.idx) B.L
    (start H ∘ B.coord) (table H ∘ B.coord) (finish H ∘ B.coord) := by
  refine ⟨B.tower,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rintro _ ⟨i,rfl⟩
  · exact B.ord _
  · exact B.equation _
  all_goals simp only [Function.comp_apply,coord_idx,L_idx]
  · exact B.openAt _ (start_open H i)
  · exact B.openAt _ (table_open H i)
  · exact B.openAt _ (finish_open H i)
  · exact ⟨start_lt_table H _,table_lt_finish H _⟩
  · rw [← B.omegaEq]
    exact B.ord_at _ _ (omega_before H i)
  · exact B.ord_at _ _ (before_start H i)
  · exact B.level_at _ _ (before_start H i)
  intro x m
  obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
  rw [B.coord_idx]
  exact ⟨⟨j,rfl⟩,(finish_lt_start H l).le⟩

def Has (i : Index H k) :=
  ∃ g, Mem T g (B.level (finish H i)) ∧ Runs T (B.idx i) g (B.level i)

theorem address (i : Index H k) : Present T B.level B.L (finish H ∘ B.coord)
    (B.idx i) ↔ B.Has i := by simp only [Present,Has,Function.comp_apply,coord_idx,L_idx]

theorem step (i : Index H k) (h : ∀ j, j < i → B.Has j) : B.Has i := by
  apply (B.address i).mp
  apply B.plan.step ⟨_,rfl⟩
  intro x m _
  obtain ⟨j,l,rfl⟩ := (B.below _ _).mp m
  exact (B.address j).mpr (h _ l)

theorem cover (min : (∃ i, ¬ B.Has i) →
    ∃ i, ¬ B.Has i ∧ ∀ j, j < i → B.Has j) (i : Index H k) : B.Has i := by
  by_contra fail
  obtain ⟨j,f,p⟩ := min ⟨i,fail⟩
  exact f (B.step _ p)

#print axioms plan
#print axioms step
#print axioms cover
end System
end OmegaY.PTO.Gap.Thin.HeadClock
