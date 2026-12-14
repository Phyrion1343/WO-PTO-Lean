import OneYTruth.Gap.NameOffset

/-!
# Recursion budgets over a parameter level

An arbitrary fixed level is accommodated by moving the first block
coordinate by more than its own. The remaining coordinates keep their
order. The last coordinate can still be subdivided as before.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U W X : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {Γ : Set (X → U)} {H : HeadData V} {C : Coding H T} {k : ℕ}

noncomputable def moveUp (H : HeadData V) (a i : Index H k) : Index H k :=
  toLex (offset H (bump H (ofLex a).1) (ofLex i).1,(ofLex i).2)

theorem move_strict (H : HeadData V) (a : Index H k) : StrictMono (moveUp H a) := by
  letI := numOrder H
  intro i j h
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp h with l|⟨e,l⟩
  · left
    apply (cast_strict H).lt_iff_lt.mp
    simp only [moveUp,ofLex_toLex,offset_cast]
    exact strict H _ ((cast_strict H) l)
  exact .inr ⟨congrArg (offset H _) e,l⟩

theorem move_above (H : HeadData V) (a i : Index H k) : a < start H (moveUp H a i) := by
  letI := numOrder H
  apply Prod.Lex.lt_iff.mpr
  left
  apply (cast_strict H).lt_iff_lt.mp
  simp only [start,setLast,moveUp,ofLex_toLex,offset_cast,bump_cast]
  exact (lt_next H _).trans_le (grows H _ _)

theorem Input.shifts {i : X → Index H k} (h : Input H Γ i) (a : Index H k)
    {f : Index H k → W} (r : ∀ {Y : Type} {Δ : Set (Y → U)} (j : Y → Index H k),
      Input H Δ j → C.Computed Δ (fun y => f (j y))) :
    C.Computed Γ (fun x => f (finish H (moveUp H a (i x)))) := by
  let old := fun v : Old V => v.val
  let π := fun z : (X × Old V) × Num V => ((z.1.1,z.2),z.1.2)
  let j := fun z : X × Num V => (toLex (z.2,(ofLex (i z.1)).2) : Index H k)
  have l : Input H (up Γ BoundedDef.nat) j :=
    ⟨Term.snd _ _,fun n => (h.rest n).fst _⟩
  have q : Def V (up (up Γ old) BoundedDef.nat)
      (fun z => f (finish H (j (z.1.1,z.2))) = C.read z.1.2) := by
    refine Def.comp (l.budget r) π ?_
    rintro _ (rfl|⟨⟨_,c⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    rcases c with rfl|⟨t,rfl⟩
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst _).fst _
  exact ((offset_def (H := H) (bump H (ofLex a).1) h.first).fst old).useNum (H := H)
    (S := fun z => f (finish H (j (z.1.1,z.2))) = C.read z.1.2) q

end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

theorem contain (x y : S.Obj) :
    ∃ i, Mem P x (M.level i) ∧ Mem P y (M.level i) := by
  obtain ⟨i,a⟩ := M.exhaustion x
  obtain ⟨j,b⟩ := M.exhaustion y
  exact ⟨max i j,M.tower.nested _ _ (le_max_left _ _) _ a,
    M.tower.nested _ _ (le_max_right _ _) _ b⟩

theorem closed {i : Index H k} (s : ∀ j, j < i → advance H j < i) :
    Closed P (M.level i) :=
  ((M.tower.space (i := i) ⟨fun x => (M.continuous _ s x).mp,s⟩).room M.head).closed M.head

theorem before_finish (i : Index H k) : start H i < finish H i :=
  (start_lt_table H _).trans (table_lt_finish H _)

theorem enlarge (x y : S.Obj) :
    ∃ i, Mem P x (M.level i) ∧ Mem P y (M.level i) ∧
      Mem P M.head.omega (M.level i) ∧ Closed P (M.level i) := by
  obtain ⟨j,a,b⟩ := M.contain x y
  have s := M.tower.nested _ _ (before_start H j).le
  exact ⟨_,s _ a,s _ b,M.omega ▸ M.number_at (omega_before H j),M.closed (start_open H j)⟩

#print axioms Input.shifts
#print axioms enlarge
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
