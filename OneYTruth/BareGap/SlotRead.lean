import OneYTruth.BareGap.SlotPlan
import OneYTruth.Gap.NameBudget

/-! Bounded definability of the cut and the first missing partial history. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {b : Num V} {S : Names.System (Index H k) X} {P : ℕ → S.Obj → S.Obj → Prop}
    {i j : Index H k}

open BoundedDef
theorem least_slot {Q : Slot H k b → Prop}
    (defn : ∀ {Y : Type} {Γ : Set (Y → U)} (i : Y → Slot H k b),
      Input H Γ (fun y => (i y).val) → Def V Γ (fun y => Q (i y)))
    (non : ∃ i, Q i) : ∃ i, Q i ∧ ∀ j, j < i → ¬Q j := by
  let L := {m : Num V // Mem V m.val b.val}
  let build (n : L) (v : Fin (k+1) → O H) : Slot H k b := ⟨toLex (n.val,toLex v),n.property⟩
  let R (n : L) (v : Fin (k+1) → O H) := Q (build n v)
  have bd : ∀ t, Mem V t b.val ↔ ∃ i : L, i.val.val = t := by
    intro t
    constructor
    · intro l
      exact ⟨⟨⟨_,(H.numbers _).mpr (Canonical.omega_sub H _ ((H.numbers _).mp b.property) _ l)⟩,l⟩,rfl⟩
    rintro ⟨i,rfl⟩
    exact i.property
  have pred : Def V {fun n : L => n.val.val} (fun x => ∃ v, R x v) := by
    refine some_vec ?_
    intro Y Δ π incl v ev
    exact defn (fun y => build (π y) (v y)) ⟨incl _ (Set.mem_singleton _),ev⟩
  obtain ⟨i,h⟩ := non
  let first (j : Slot H k b) : L := ⟨(ofLex j.val).1,j.property⟩
  obtain ⟨a,p,l⟩ := choose_min H bd pred ⟨first i,ofLex (ofLex i.val).2,h⟩
  have q : Visible H _ (R a) := by
    intro Y Γ v e
    exact defn (fun x => build a (v x)) ⟨Term.const a.val.val,e⟩
  obtain ⟨v,e,m⟩ := least_vec q p
  refine ⟨build a v,e,?_⟩
  intro j lt h
  letI := numOrder H
  rcases Prod.Lex.lt_iff.mp (show j.val < (build a v).val from lt) with t | ⟨u,t⟩
  · exact l (first j) t ⟨ofLex (ofLex j.val).2,h⟩
  have r : R (first j) (ofLex (ofLex j.val).2) := h
  rw [show first j = a from Subtype.ext u] at r
  exact m _ t r

namespace Model
variable {C : Coding H P} (M : Model H b S P) {Y Z : Type} {Δ : Set (Z → U)}
theorem level_query (q : HeadClock.Model.Query S C) {i : Z → Slot H k b} (h : Input H Δ (fun z => (i z).val)) :
    C.Computed Δ (fun z => M.level (i z)) :=
  Coding.Computed.of_members M.head ((q (fun z => (i z).val) h).congr fun _ => (M.level_show _ _).symm)

theorem ord_query (q : HeadClock.Model.Query S C) {i : Z → Slot H k b} (h : Input H Δ (fun z => (i z).val)) :
    C.Computed Δ (fun z => M.idx (i z)) :=
  Coding.Computed.of_members M.head (((Coding.Computed.new C Δ).mem
    ((M.level_query q h).fst _)).and (Coding.Computed.new C Δ).ord |>.congr
      fun z => (M.trace (i z.1) _).symm)


set_option maxHeartbeats 500000 in
theorem budget (q : HeadClock.Model.Query S C) {Γ : Set (Y → U)}
    {i : Y → Slot H k b} (h : Input H Γ (fun y => (i y).val)) :
    C.Computed Γ (fun y => M.level (i y).high) := by
  let f (y : Y) (w : O H) : Slot H k b := ⟨setLast H (i y).val w,(i y).property⟩
  let old := fun v : Old V => v.val
  let π := fun z : (Y × Old V) × O H => ((z.1.1,z.2),z.1.2)
  have test : Def V (up (up Γ old) (digit H))
      (fun z => M.level (f z.1.1 z.2) = C.read z.1.2) := by
    let j (z : Y × O H) := f z.1 z.2
    have he : Input H (up Γ (digit H)) (fun z => (j z).val) := h.set
    have hu : Def V (up (up Γ (digit H)) old)
        (fun z => M.level (j z.1) = C.read z.2) := M.level_query (i := j) q he
    refine Def.comp hu π ?_
    rintro _ (rfl|⟨⟨_,c⟩,rfl⟩)
    · exact (Term.snd _ _).fst _
    rcases c with rfl|⟨t,rfl⟩
    · exact Term.snd _ _
    exact ((show Term Γ t.val from .inl t.property).fst _).fst _
  exact ((finish_last (x := fun z => last H (i z).val) (h.rest (Fin.last k))).fst old).bind
    (digit_bound H) (S := fun z => M.level (f z.1.1 z.2) = C.read z.1.2) test


theorem available (q : HeadClock.Model.Query S C) (r : M.NextRows)
    (i : Slot H k b) : M.Has i := by
  by_contra n
  have d : ∀ {Y : Type} {Γ : Set (Y → U)} (i : Y → Slot H k b),
      Input H Γ (fun y => (i y).val) → Def V Γ (fun y => ¬ M.Has (i y)) := by
    intro Y Γ i h
    exact ((M.budget q h).has (M.ord_query q h) (M.level_query q h)).neg
  obtain ⟨j,u,v⟩ := least_slot (Q := fun i => ¬M.Has i) d ⟨i,n⟩
  exact u (M.step r j fun l p => not_not.mp (v l p))

#print axioms available
end Model

end OmegaY.PTO.Gap.Thin.HeadClock.Segment
