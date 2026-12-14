import OneYTruth.Gap.Defined

/-! Arbitrary declared numerical domains. Put all unused numbers first,
in their ordinary order. No evaluation of the order program outside its
domain is needed. -/
namespace OmegaY.PTO.Gap.Declared
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Second.Formula Descent Readback Geo Ordinal
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {d : Option ℕ} {r : ℕ}

def padded (W : ℕ → N → N → Prop) (d : Option ℕ) (r : ℕ) (x y : N) : Prop :=
  (¬inside W d x ∧ ¬inside W d y ∧ W lessIndex x y) ∨
    (inside W d y ∧ (¬inside W d x ∨ W r x y))

theorem outside {x y : N} (e : ¬inside W d y) :
    padded W d r x y ↔ ¬inside W d x ∧ W lessIndex x y := by
  simp [padded,e]

theorem within {x y : N} (e : inside W d x) (f : inside W d y) :
    padded W d r x y ↔ W r x y := by
  simp [padded,e,f]

theorem linear (base : IsStrictTotalOrder N (W lessIndex))
    (lin : IsStrictTotalOrder {x // inside W d x} (fun x y => W r x.val y.val)) :
    IsStrictTotalOrder N (padded W d r) where
  irrefl x := by
    by_cases h : inside W d x
    · exact fun e => lin.irrefl ⟨x,h⟩ ((within h h).mp e)
    · exact fun e => base.irrefl x ((outside h).mp e).2
  trans x y z := by
    by_cases a : inside W d x <;> by_cases b : inside W d y <;>
      by_cases c : inside W d z <;> simp only [padded,a,b,c,not_true_eq_false,
        not_false_eq_true,true_and,false_and,or_false,false_or,true_or,implies_true,false_implies]
    · exact lin.trans ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩
    · exact base.trans _ _ _
  trichotomous x y := by
    by_cases a : inside W d x <;> by_cases b : inside W d y
    · rw [within a b,within b a]
      exact fun u v => congrArg Subtype.val (lin.trichotomous ⟨x,a⟩ ⟨y,b⟩ u v)
    · exact fun _ ne => (ne (.inr ⟨a,.inl b⟩)).elim
    · exact fun ne => (ne (.inr ⟨b,.inl a⟩)).elim
    · simp only [outside a,outside b,a,b,not_false_eq_true,true_and]
      exact base.trichotomous x y

theorem accessible {x : ℕ} (h : ¬inside standard d x) :
    Acc (padded standard d r) x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    constructor
    intro y l
    obtain ⟨hy,lt⟩ := (outside h).mp l
    rw [standard_less] at lt
    exact ih y lt hy

theorem well (wo : IsWellOrder {x // inside standard d x}
    (fun x y => standard r x.val y.val)) : IsWellOrder ℕ (padded standard d r) := by
  have ord : IsStrictTotalOrder ℕ (standard lessIndex) := by
    rw [standard_less]
    infer_instance
  letI := wo
  have lin := linear (d := d) (r := r) ord inferInstance
  refine { trichotomous := lin.trichotomous, wf := ?_ }
  have acc : ∀ x : {x // inside standard d x}, Acc (padded standard d r) x.val := by
    intro x
    induction x using wo.wf.induction with
    | h x ih =>
      constructor
      intro y l
      by_cases hy : inside standard d y
      · exact ih ⟨y,hy⟩ ((within hy x.property).mp l)
      · exact accessible hy
  exact ⟨fun x => by
    by_cases q : inside standard d x
    · exact acc ⟨x,q⟩
    · exact accessible q⟩

theorem induction [Nonempty N] (m : ModelOf paBase W D) (ti : OnDomain W D d r) :
    Induct D (padded W d r) := by
  intro p hp prog
  obtain ⟨O,ord,z,s,u,_⟩ := m.pa
  obtain ⟨ord',zero',R,eq⟩ := RawModel.of_raw O ord z s u (m.ti_with hp)
  have dom : Ad R.M (inside W d) := by
    cases d with
    | none => exact (R.M.idFn.eq R.M.idFn).of_eq fun _ => by simp [inside]
    | some i => exact R.relation i R.M.idFn R.M.idFn
  have pred : Ad R.M p := by
    rw [Ad,eq]
    exact Definable.predicate W p
  have aux := dom.neg.imp pred
  rw [Ad,eq] at aux
  have first : ∀ x, ¬inside W d x → p x := by
    apply m.ti _ (m.closed hp aux)
    intro x ih h
    apply prog
    intro y l
    exact ih y ((outside h).mp l).2 ((outside h).mp l).1
  intro x
  by_cases e : inside W d x
  · refine ti _ hp (fun a ha ih => prog a ?_) x e
    intro b l
    by_cases hb : inside W d b
    · exact ih b hb ((within hb ha).mp l)
    · exact first _ hb
  exact first _ e

#print axioms well
#print axioms induction

end OmegaY.PTO.Gap.Declared
