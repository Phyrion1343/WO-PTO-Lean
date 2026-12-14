import OneYTruth.Gap.HistoryNames
import OneYTruth.Gap.BoundedSep

/-!
# Least address of a bounded-definable class

Only the external number of coordinates is treated by induction.
For each internal coordinate the proof uses one separation followed
by regularity in the background. No code of the full lexicographic
order, and no external well-order assumption, are needed.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}

def digit (H : HeadData V) (x : O H) : U := (obj H x).val

theorem digit_bound (H : HeadData V) (u : U) :
    Mem V u H.height ↔ ∃ i, digit H i = u := by
  constructor
  · intro m
    obtain ⟨i,l,rfl⟩ := ((chart H).old _).mp m
    exact ⟨⟨i,l⟩,rfl⟩
  rintro ⟨i,rfl⟩
  exact i.property

theorem choose_min (H : HeadData V) {e : Y → U} {b : U} {P : Y → Prop}
    (bound : ∀ u, Mem V u b ↔ ∃ i, e i = u)
    (defn : Def V {e} P) (non : ∃ y, P y) :
    ∃ y, P y ∧ ∀ x, Mem V (e x) (e y) → ¬P x := by
  obtain ⟨s,t,d⟩ := defn.separate H b (fun y => (bound _).mpr ⟨y,rfl⟩)
  obtain ⟨y,h⟩ := non
  obtain ⟨u,m,l⟩ := Canonical.regular H s ⟨_,(d y).mpr h⟩
  obtain ⟨v,rfl⟩ := (bound _).mp (t _ m)
  exact ⟨v,(d _).mp m,fun x q p => l _ q ((d _).mpr p)⟩

def Visible (H : HeadData V) (k : ℕ) (P : (Fin k → O H) → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (v : X → Fin k → O H),
    (∀ j, Term Γ (fun x => digit H (v x j))) → Def V Γ (fun x => P (v x))

theorem some_vec {X : Type} {Γ : Set (X → U)}
    {P : X → (Fin k → O H) → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), (∀ t ∈ Γ, Term Δ (t ∘ π)) →
      ∀ v : Y → Fin k → O H, (∀ j, Term Δ (fun y => digit H (v y j))) →
        Def V Δ (fun y => P (π y) (v y))) :
    Def V Γ (fun x => ∃ v, P x v) := by
  induction k generalizing X with
  | zero =>
    refine (p id (fun _ m => .inl m) (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).congr ?_
    intro x
    exact ⟨fun t => ⟨_,t⟩,fun ⟨v,h⟩ => Subsingleton.elim v (Fin.elim0 : Fin 0 → O H) ▸ h⟩
  | succ k ih =>
    have q : Def V (up Γ (digit H)) (fun z => ∃ v : Fin k → O H,
        P z.1 (Fin.cons z.2 v)) := by
      refine ih ?_
      intro Y Δ π incl v ev
      refine p (Prod.fst ∘ π) (fun t h =>
        ((show Term Γ t from .inl h).fst _).comp π incl)
        (fun y => Fin.cons (π y).2 (v y)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact (Term.snd Γ _).comp π incl
      | succ j => simp only [Fin.cons_succ]; exact ev _
    refine (q.ex (digit_bound H)).congr ?_
    intro x
    constructor
    · rintro ⟨u,v,h⟩
      exact ⟨_,h⟩
    rintro ⟨v,t⟩
    exact ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using t⟩

theorem least_vec {P : (Fin k → O H) → Prop}
    (defn : Visible H k P) (non : ∃ v, P v) :
    ∃ v, P v ∧ ∀ u, (toLex u : Lex (Fin k → O H)) < toLex v → ¬P u := by
  induction k with
  | zero =>
    obtain ⟨v,h⟩ := non
    exact ⟨v,h,fun _ ⟨j,_⟩ => Fin.elim0 j⟩
  | succ k ih =>
    let Q (u : O H) (v : Fin k → O H) := P (Fin.cons u v)
    have pred : Def V {digit H} (fun x => ∃ v, Q x v) := by
      refine some_vec ?_
      intro Y Δ π incl v ev
      refine defn (fun y => Fin.cons (π y) (v y)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact incl _ (Set.mem_singleton _)
      | succ j => simp only [Fin.cons_succ]; exact ev _
    obtain ⟨v,h⟩ := non
    have t : ∃ u w, Q u w := ⟨v 0,Fin.tail v,by simpa only [Q,Fin.cons_self_tail] using h⟩
    obtain ⟨a,m,l⟩ := choose_min H (digit_bound H) pred t
    have tail : Visible H k (Q a) := by
      intro X Γ u e
      refine defn (fun x => Fin.cons a (u x)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact Term.const _
      | succ j => simp only [Fin.cons_succ]; exact e _
    obtain ⟨b,r,s⟩ := ih tail m
    refine ⟨_,r,?_⟩
    rintro u ⟨i,eq,lt⟩ d
    have t : Q (u 0) (Fin.tail u) := by simpa only [Q,Fin.cons_self_tail] using d
    cases i using Fin.cases with
    | zero =>
      simp only [Pi.toLex_apply,Fin.cons_zero] at lt
      exact l _ lt ⟨_,t⟩
    | succ i =>
      have first : u 0 = a := by simpa only [Pi.toLex_apply,Fin.cons_zero] using eq 0 (Fin.succ_pos i)
      rw [first] at t
      apply s _ _ t
      refine ⟨i,fun j m => ?_,?_⟩
      · simpa only [Pi.toLex_apply,Fin.cons_succ,Fin.tail] using eq j.succ (Fin.succ_lt_succ_iff.mpr m)
      simpa only [Pi.toLex_apply,Fin.cons_succ,Fin.tail] using lt

def Readable (H : HeadData V) (k : ℕ) (P : Index H k → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} (i : X → Index H k),
    Term Γ (fun x => (ofLex (i x)).1.val) →
    (∀ j, Term Γ (fun x => digit H (ofLex (ofLex (i x)).2 j))) →
      Def V Γ (fun x => P (i x))

theorem least_address {P : Index H k → Prop} (defn : Readable H k P) (non : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  let Q (n : Num V) (v : Fin (k+1) → O H) := P (toLex (n,toLex v))
  have pred : Def V {fun n : Num V => n.val} (fun x => ∃ v, Q x v) := by
    refine some_vec ?_
    intro Y Δ π incl v ev
    exact defn (fun y => toLex (π y,toLex (v y))) (incl _ (Set.mem_singleton _)) ev
  obtain ⟨i,h⟩ := non
  obtain ⟨a,p,l⟩ := choose_min H (BoundedDef.numbers H) pred
    ⟨(ofLex i).1,ofLex (ofLex i).2,h⟩
  have q : Visible H _ (Q a) := by
    intro X Γ v e
    exact defn (fun x => toLex (a,toLex (v x))) (Term.const a.val) e
  obtain ⟨v,e,m⟩ := least_vec q p
  refine ⟨toLex (a,toLex v),e,?_⟩
  intro j lt h
  letI := numOrder H
  rcases Prod.Lex.lt_iff.mp lt with b | ⟨u,b⟩
  · exact l _ b ⟨ofLex (ofLex j).2,h⟩
  have t : Q (ofLex j).1 (ofLex (ofLex j).2) := h
  rw [show (ofLex j).1 = a from u] at t
  exact m _ b t

#print axioms least_address
end OmegaY.PTO.Gap.Thin.HeadClock
