import OneYTruth.Gap.NameDifference
import OneYTruth.Gap.Thin

/-!
# Recovering the old carrier at its height

The old head is transitive and has its own V=L histories. Their
upward absoluteness identifies them with corresponding target
levels. For the reverse inclusion apply V=L to an old ordinal
itself. The level witnessing its constructibility must be above
its address, since that ordinal is born exactly at its address.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct Levels.History Certificates Parse
attribute [local instance] indexOrder
variable {U W X Y F J N : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P} {M : Model H k S P}

def oldWindow (G : HeadData T) : Window (part T) T where
  toPassage := Bound.includeHead G
  read := well_old G
  nums := fun h => ⟨⟨_,G.closed G.shared (h _ G.least.1)⟩,rfl⟩

namespace Model

def Available (M : Model H k S P) := ∀ i, M.Has i

theorem available (M : Model H k S P) (q : Query S C)
    (gen : ∀ i, ∃ R, M.Generation i R ∧ C.Binary R) : M.Available := by
  intro i
  have t := M.certificates q gen i
  rw [M.rows.member] at t
  exact t

theorem available_iff (M : Model H k S P) (i : Index H k) : M.Has i ↔
    ∃ g, Mem P g (M.level (finish H i)) ∧ Runs P (M.idx i) g (M.level i) := by
  rw [M.rows.member]
  rfl

variable (M)

theorem idx_mem (i j : Index H k) : Mem P (M.idx i) (M.idx j) ↔ i < j := by
  rw [M.below]
  simp

theorem ord_idx (i : Index H k) : Head.Ord P (M.idx i) :=
  (M.ordinal_iff _).mpr ⟨_,rfl⟩

theorem at_old (u : M.Available) (vl : Constructible Truth.checks (part P))
    (x : S.Obj) (m : Mem P x M.head.carrier) :
    ∃ j, Mem P (M.idx j) M.head.height ∧ Mem P (M.level j) M.head.carrier ∧
      Mem P x (M.level j) := by
  let old : Old P := ⟨x,(M.head.old _).mpr m⟩
  obtain ⟨i,g,b,r,e⟩ := vl old
  rw [Truth.local_exact] at r
  have hi := (M.head.height_iff i).mpr r.1
  have t : Runs P i.val g.val b.val :=
    ((oldWindow M.head).history_absolute M.head i g b).mp r
  obtain ⟨j,h⟩ := (M.ordinal_iff _).mp t.1
  rw [← h] at t hi
  obtain ⟨_,_,a⟩ := u j
  have eq := (unique M.head a t).2
  exact ⟨j,hi,by rw [eq]; exact (M.head.old _).mp b.property,by rw [eq]; exact e⟩

theorem at_height (u : M.Available) (vl : Constructible Truth.checks (part P))
    {i : Index H k} (h : M.idx i = M.head.height) : M.level i = M.head.carrier := by
  apply Canonical.ext M.head
  intro x
  constructor
  · intro m
    obtain ⟨v,l,rfl⟩ := (M.level_show _ _).mp m
    have t : Mem P (M.idx (S.stage v)) M.head.height := h ▸ (M.idx_mem _ _).mpr l
    have r := (M.head.old _).mp ((M.head.ordinals _).mp t).1
    obtain ⟨j,_,y,z⟩ := M.at_old u vl _ r
    have lt := (S.born_test (M.number_born _) j).mp ((M.level_show _ _).mp z)
    exact M.head.trans _ y _ ((M.level_show _ _).mpr ⟨v,lt,rfl⟩)
  intro m
  obtain ⟨j,l,_,b⟩ := M.at_old u vl _ m
  rw [← h] at l
  exact M.tower.nested _ _ ((M.idx_mem _ _).mp l).le _ b

theorem height_row (u : M.Available) (vl : Constructible Truth.checks (part P))
    {c g z : S.Obj} (r : Runs P c g z) (l : Mem P M.head.height c) :
    ∃ d t, Levels.Row P g M.head.height M.head.carrier d t := by
  obtain ⟨i,h⟩ := (M.ordinal_iff _).mp M.head.height_ord
  obtain ⟨_,_,run⟩ := u i
  have a := M.at_height u vl h
  rw [h,a] at run
  obtain ⟨d,t,m⟩ := run.2.2.2.2
  exact ⟨d,t,(coherent M.head run r (.inr rfl) (.inl l) _ _ _).mp m⟩

theorem top (u : M.Available) (vl : Constructible Truth.checks (part P))
    {c x : S.Obj} (o : Head.Ord P c) (l : Mem P M.head.height c)
    (cov : Bool) (m : cov = true → ∀ i, M.idx i = c → Mem P x (M.level i)) :
    Thin.Top Truth.checks P cov c x := by
  obtain ⟨i,rfl⟩ := (M.ordinal_iff _).mp o
  obtain ⟨g,_,r⟩ := u i
  obtain ⟨d,t,a⟩ := M.height_row u vl r l
  exact ⟨g,_,by rw [Truth.local_exact]; exact r,
    ⟨_,_,d,t,(M.head.nameHeight _).mpr rfl,(M.head.nameA _).mpr rfl,a⟩,fun e => m e _ rfl⟩

#print axioms at_height
#print axioms height_row
#print axioms top
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
