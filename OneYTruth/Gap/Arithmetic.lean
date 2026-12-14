import OneYTruth.Gap.Reduct

/-!
# Arithmetic comprehension from a first-order separation fragment

The input is set regularity and the following specific separation instances.
Each instance selects from the number object with a bounded formula. Its
number quantifiers are restricted to that object. Atomic program tests are
abbreviations whose graphs must be supplied at the interpretation site.
Only the two first-order number-axiom families are imported from the
arithmetic language. Neither set induction nor comprehension is postulated.
-/

namespace OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula

def emptyAx : Formula := .ex 0 (.all 1 (.neg (.rel 0 1 0)))
def numAx : Formula := .ex 0 (number 0)
def regAx : Formula :=
  .imp (.ex 1 (.rel 0 1 0))
    (.ex 1 (.and (.rel 0 1 0) (.all 2 (.imp (.rel 0 2 1) (.neg (.rel 0 2 0))))))
def lessAx : Formula :=
  .imp (.and (number 0) (number 1))
    (.and (.imp (.rel 0 0 1) (.rel (2*lessIndex+2) 0 1))
      (.imp (.rel (2*lessIndex+2) 0 1) (.rel 0 0 1)))

/-- z=0 is a fresh variable for the selected set. The translation of
an arithmetical matrix never mentions z. -/
def sepAx (i : ℕ) (p : Formula) : Formula :=
  let cond := (number (nv i)).and (body p)
  let inside := Formula.rel 0 (nv i) 0
  .ex 0 (.all (nv i) (.and (inside.imp cond) (cond.imp inside)))

inductive Core : Formula → Prop
  | empty : Core emptyAx
  | num : Core numAx
  | reg : Core regAx
  | less : Core lessAx
  | laws {p} : paBase p → Core (tr p)
  | sep (i : ℕ) {p} : Formula.arith p → Core (sepAx i p)

variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
  {σ : ℕ → U} {ζ : ℕ → U → Prop}

theorem syntactic (p : Formula) (hp : p.arith) :
    ¬ (body p).free false 0 := by
  induction p with
  | eq | rel | mem => simp [body,free,nv,sv]
  | neg _ ih => exact ih hp
  | and _ _ ih jh => exact fun h => h.elim (ih hp.1) (jh hp.2)
  | ex x p ih =>
    simp only [body,free,number,nv]
    exact fun h => h.2.elim (by omega) (ih hp)
  | exSet => exact hp.elim

def Regular (V : ℕ → U → U → Prop) : Prop :=
  ∀ a, (∃ z, Mem V z a) → ∃ z, Mem V z a ∧ ∀ w, Mem V w z → ¬Mem V w a

structure Frame (V : ℕ → U → U → Prop) (D : (U → Prop) → Prop) : Prop where
  non : ∃ A, D A
  core : ∀ p, Core p → Valid V D p

namespace Frame
variable [Nonempty U] (M : Frame V D)
include M

theorem sorts : InhabitedSorts V := by
  obtain ⟨A,hA⟩ := M.non
  let σ := fun _ : ℕ => Classical.arbitrary U
  obtain ⟨x,hx⟩ := M.core _ .num σ (fun _ => A) (fun _ => hA)
  obtain ⟨e,he⟩ := M.core _ .empty σ (fun _ => A) (fun _ => hA)
  refine ⟨⟨x,?_⟩,e,?_⟩
  · simpa only [NatObj,number,Real,update_self] using hx
  · intro y hy
    have no := (real_all _ _).mp he y
    simp only [Real,update_self,update_of_ne (by decide : (0:ℕ) ≠ 1)] at no
    exact (no hy).elim

omit [Nonempty U] in
theorem regular : Regular V := by
  obtain ⟨A,hA⟩ := M.non
  intro a
  have h := M.core _ .reg (fun _ => a) (fun _ => A) (fun _ => hA)
  simpa (disch := decide) only [regAx,real_imp,real_all,Real,Mem,update_self,update_of_ne] using h

omit [Nonempty U] in
theorem order (x y : Num V) : Mem V x.val y.val ↔ Tests V lessIndex x y := by
  obtain ⟨A,hA⟩ := M.non
  let σ := update (fun _ : ℕ => x.val) 1 y.val
  have l := M.core _ .less σ (fun _ => A) (fun _ => hA)
  simp (disch := decide) only [σ,lessAx,real_imp,Real,number,update_self,update_of_ne] at l
  exact ⟨(l ⟨x.property,y.property⟩).1,(l ⟨x.property,y.property⟩).2⟩

omit [Nonempty U] in
theorem separate {p : Formula} (hp : p.arith) (i : ℕ)
    (ρ : ℕ → Num V) (η : ℕ → Num V → Prop) (ok : ∀ j, Reals V (η j)) :
    Reals V (fun x => p.Real (Tests V) (Reals V) (update ρ i x) η) := by
  obtain ⟨A,hA⟩ := M.non
  obtain ⟨σ,ag,_⟩ := pack (k := width p) ρ η ok
  obtain ⟨a,ha⟩ := M.core _ (.sep i hp) σ (fun _ => A) (fun _ => hA)
  rw [real_all] at ha
  have spec (x : U) : Mem V x a ↔ NatObj V x ∧
      (body p).Real V D (update σ (nv i) x) (fun _ => A) := by
    have h := ha x
    rw [Real,real_imp,real_imp] at h
    have ne : nv i ≠ 0 := by unfold nv; omega
    rw [show update (update σ 0 a) (nv i) x = update (update σ (nv i) x) 0 a from
      update_comm ne.symm _ _ _] at h
    simp only [Real,number,update_of_ne ne,update_self,real_update (syntactic _ hp)] at h
    exact ⟨h.1,h.2⟩
  refine ⟨a,fun x h => ((spec x).mp h).1,?_⟩
  funext x
  apply propext
  rw [read,spec,correctness p (ag.num i x)]
  exact and_iff_right x.property

omit [Nonempty U] in
theorem induction : Induct (Reals V) (Tests V lessIndex) := by
  intro P h step x
  let p : Formula := .neg (.mem 0 0)
  have adm : Reals V (fun x => ¬P x) := by
    have l := M.separate (p := p) (by trivial) 0 (fun _ => x) (fun _ => P) (fun _ => h)
    simpa only [p,Real,update_self] using l
  obtain ⟨a,ha,eq⟩ := adm
  have hit (y : Num V) : Mem V y.val a ↔ ¬P y := Iff.of_eq (congrFun eq y)
  by_contra no
  obtain ⟨z,hz,min⟩ := M.regular a ⟨x.val,(hit x).mpr no⟩
  let y : Num V := ⟨z,ha z hz⟩
  apply (hit y).mp hz
  apply step
  intro u hu
  exact Classical.byContradiction fun h => min u.val ((M.order u y).mpr hu) ((hit u).mpr h)

theorem aca : ModelOf paBase (Tests V) (Reals V) := by
  obtain ⟨e,he⟩ := M.sorts.real
  refine ⟨⟨_,e,he,rfl⟩,?_⟩
  intro p h
  cases h with
  | number h => exact (valid_iff M.non M.sorts _).mp (M.core _ (.laws h))
  | induction => exact induction_valid M.induction
  | @comp p x X hp fresh =>
    intro ρ η hη
    let A := fun y => p.Real (Tests V) (Reals V) (update ρ x y) η
    refine ⟨A,M.separate hp x ρ η hη,?_⟩
    rw [real_all]
    intro y
    simp only [Real,real_imp,update_self,real_updateSet fresh]
    exact ⟨fun h => h,fun h => h⟩

end Frame

end OmegaY.PTO.Gap.Reduct
#print axioms OmegaY.PTO.Gap.Reduct.Frame.aca
