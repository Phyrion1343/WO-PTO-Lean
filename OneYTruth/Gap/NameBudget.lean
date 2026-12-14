import OneYTruth.Gap.BudgetRead

/-!
# Discharging the first-missing-history test

The input is a presentation of names, together with the bounded
query saying a name has a representative earlier than an address.
Equality, membership, and this query suffice to evaluate the test.
No coding of a function assigning levels to all addresses is required.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef OneY.PairPTO.ACA.Second Formula Function
open Levels.History Certificates
attribute [local instance] indexOrder
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}
  {H : HeadData V} {Γ : Set (X → U)} {Δ : Set (Z → U)} {k : ℕ}
  {u v w : X → W} {C : Coding H T}

namespace Coding.Computed

theorem ord (u' : C.Computed Γ u) : Def V Γ (fun x => Head.Ord T (u x)) := by
  have m (i : ℕ) : Matrix false (transSet i) := Val.all_matrix _
    (Val.imp_matrix (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _))))
  have t : Matrix false (ordSet 0) := .both (m _)
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (m _)))
  exact (pure t (fun x _ => u x) (fun _ => u')).congr fun _ =>
    Head.ord_real 0 (by decide) (by decide) (by decide)

theorem runs (u' : C.Computed Γ u) (v' : C.Computed Γ v) (w' : C.Computed Γ w) :
    Def V Γ (fun x => Runs T (u x) (v x) (w x)) := by
  let σ := fun x (i : ℕ) => if i = 0 then u x else if i = 1 then v x else w x
  have t (i : ℕ) : C.Computed Γ (fun x => σ x i) := by
    by_cases a : i = 0
    · subst i; exact u'
    by_cases b : i = 1
    · subst i; exact v'
    simp only [σ,if_neg a,if_neg b]; exact w'
  exact (pure (Levels.Syntax.history_matrix Truth.checks) σ t).congr fun _ =>
    Levels.history_real (Truth.checked T)

theorem has (u' : C.Computed Γ u) (v' : C.Computed Γ v) (w' : C.Computed Γ w) :
    Def V Γ (fun x => ∃ g, Mem T g (u x) ∧ Runs T (v x) g (w x)) :=
  ex (C := C) (P := fun x g => Mem T g (u x) ∧ Runs T (v x) g (w x))
    (((new C Γ).mem (u'.fst _)).and ((v'.fst _).runs (new C Γ) (w'.fst _)))

end Coding.Computed

structure Input (H : HeadData V) (Γ : Set (X → U)) (i : X → Index H k) : Prop where
  first : Term Γ (fun x => (ofLex (i x)).1.val)
  rest : ∀ j, Term Γ (fun x => digit H (ofLex (ofLex (i x)).2 j))

namespace Input
variable {i : X → Index H k}

theorem fst (h : Input H Γ i) (f : Y → U) : Input H (up Γ f) (fun z => i z.1) :=
  ⟨h.first.fst _,fun j => (h.rest j).fst _⟩

theorem set (h : Input H Γ i) :
    Input H (up Γ (digit H)) (fun z => setLast H (i z.1) z.2) := by
  refine ⟨h.first.fst _,?_⟩
  intro j
  by_cases p : j = Fin.last k
  · simp only [setLast,ofLex_toLex,if_pos p]
    exact Term.snd _ _
  simp only [setLast,ofLex_toLex,if_neg p]
  exact (h.rest j).fst _

theorem budget (h : Input H Γ i) {f : Index H k → W}
    (r : ∀ {Y : Type} {Δ : Set (Y → U)} (j : Y → Index H k),
      Input H Δ j → C.Computed Δ (fun y => f (j y))) :
    C.Computed Γ (fun x => f (finish H (i x))) := by
  let old := fun v : Old V => v.val
  let π := fun z : (X × Old V) × O H => ((z.1.1,z.2),z.1.2)
  have q : Def V (up (up Γ old) (digit H))
      (fun z => f (setLast H (i z.1.1) z.2) = C.read z.1.2) := by
    refine Def.comp (r _ h.set) π ?_
    rintro _ (rfl|⟨⟨_,c⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    rcases c with rfl|⟨t,rfl⟩
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst _).fst _
  exact ((finish_last (x := fun z => last H (i z)) (h.rest (Fin.last k))).fst old).bind
    (digit_bound H) (S := fun z => f (setLast H (i z.1.1) z.2) = C.read z.1.2) q

end Input

namespace Model
variable {Y F J N : Type}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P} {M : Model H k S P}

def Query (S : Names.System (Index H k) Y) {P : ℕ → S.Obj → S.Obj → Prop} (C : Coding H P) :=
  ∀ {Z : Type} {Δ : Set (Z → U)} (i : Z → Index H k), Input H Δ i →
    Def V (up Δ (fun a : Old V => a.val)) (fun z => C.read z.2 ∈ S.level (i z.1))

variable (M)
theorem level_query (q : Query S C) {i : Z → Index H k} (h : Input H Δ i) :
    C.Computed Δ (fun z => M.level (i z)) :=
  Coding.Computed.of_members M.head ((q _ h).congr fun _ => (M.level_show _ _).symm)

theorem ord_query (q : Query S C) {i : Z → Index H k} (h : Input H Δ i) :
    C.Computed Δ (fun z => M.idx (i z)) :=
  Coding.Computed.of_members M.head (((Coding.Computed.new C Δ).mem
    ((M.level_query q h).fst _)).and (Coding.Computed.new C Δ).ord |>.congr
      fun z => (M.trace (i z.1) _).symm)

theorem has_query (q : Query S C) : Readable H k M.Has := by
  intro Y Δ i a b
  have h : Input H Δ i := ⟨a,b⟩
  have u := h.budget (C := C) (f := M.level) (fun _ h => M.level_query q h)
  exact (u.has (M.ord_query q h) (M.level_query q h)).congr fun z => by
    unfold Has
    rw [M.rows.member]

theorem no_first (q : Query S C) :
    (∃ i, ¬M.Has i) → ∃ i, ¬M.Has i ∧ ∀ j, j < i → M.Has j := by
  intro e
  obtain ⟨i,b,t⟩ := least_address
    (P := fun i => ¬M.Has i) (fun i a b => (M.has_query q i a b).neg) e
  exact ⟨i,b,fun j l => not_not.mp (t j l)⟩

theorem cover (q : Query S C) (ok : ∀ i, ∃ R, M.Generation i R ∧ M.Tests i R)
    (i : Index H k) : M.Has i := by
  by_contra n
  obtain ⟨j,b,h⟩ := M.no_first q ⟨i,n⟩
  exact b (M.step ok j h)

#print axioms has_query
#print axioms cover
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
