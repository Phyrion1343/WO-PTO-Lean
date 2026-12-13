import OneYTruth.ACA.Infinitary
import Mathlib.SetTheory.Ordinal.Rank

/-!
# Reading off the height of the target order

A cut-free derivation of a sequent of positive literals can end only
in an application of the progress rule. A premise can already certify
some member of the old sequent, or it certifies the newly inserted
predecessor. The latter case, for every premise, constructs accessibility
of the principal point. No well-foundedness of the target is needed here.
-/
namespace OneY.PairPTO.ACA
open Ordinal

variable {R : Nat → Nat → Prop} {h : Ordinal.{0}} {Γ : Set Form} {a : Nat}

theorem Der.positive (d : Der R 0 h Γ)
    (p : ∀ F ∈ Γ, ∃ x, F = Form.lit true x) :
    ∃ x, Form.lit true x ∈ Γ ∧ ∃ acc : Acc R x, acc.rank ≤ h := by
  induction d with
  | ax _ neg =>
    obtain ⟨_,eq⟩ := p _ neg
    cases eq
  | conj mem _ _ _ =>
    obtain ⟨_,eq⟩ := p _ mem
    cases eq
  | disj mem _ _ _ _ =>
    obtain ⟨_,eq⟩ := p _ mem
    cases eq
  | cut sm => cases sm
  | @prog h Γ n pos g lt _ ih =>
    by_cases old : ∃ x, Form.lit true x ∈ Γ ∧ ∃ acc : Acc R x, acc.rank ≤ h
    · exact old
    have pred : ∀ i, R i n → ∃ acc : Acc R i, acc.rank < h := by
      intro i ri
      obtain ⟨j,hj,acc,low⟩ := ih i ri (by
        intro F mem
        rcases Set.mem_insert_iff.mp mem with rfl | mem
        · exact ⟨i,rfl⟩
        · exact p _ mem)
      have b := lt_of_le_of_lt low (lt i ri)
      rcases Set.mem_insert_iff.mp hj with eq | mem
      · cases eq
        exact ⟨acc,b⟩
      · exact (old ⟨j,mem,acc,b.le⟩).elim
    have acc : Acc R n := .intro n (fun i ri => (pred i ri).choose)
    refine ⟨n,pos,acc,?_⟩
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    intro i
    exact Order.succ_le_iff.mpr (pred i.val i.property).choose_spec

theorem Der.accessible (d : Der R 0 h {Form.lit true a}) :
    ∃ acc : Acc R a, acc.rank ≤ h := by
  obtain ⟨x,mem,hx⟩ := d.positive (by
    intro F mem
    exact ⟨a,Set.mem_singleton_iff.mp mem⟩)
  cases Set.mem_singleton_iff.mp mem
  exact hx

theorem wellFounded_of_der (d : ∀ x, ∃ g, Der R 0 g {Form.lit true x}) :
    WellFounded R :=
  .intro fun x => (d x).choose_spec.accessible.choose

variable [IsWellOrder Nat R]

theorem Der.readOff (d : Der R 0 h {Form.lit true a}) : typein R a ≤ h := by
  rw [← IsWellFounded.rank_eq_typein]
  exact d.accessible.choose_spec

theorem type_le_of_bounded {e : Ordinal.{0}}
    (d : ∀ x, ∃ g < e, Der R 0 g {Form.lit true x}) : type R ≤ e := by
  apply le_of_forall_lt
  intro b hb
  obtain ⟨x,rfl⟩ := typein_surj R hb
  obtain ⟨_,lt,pr⟩ := d x
  exact lt_of_le_of_lt pr.readOff lt

theorem type_le_of_der (d : ∀ x, Der R 0 h {Form.lit true x}) :
    type R ≤ Order.succ h :=
  type_le_of_bounded fun x => ⟨h,Order.lt_succ _,d x⟩

end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.wellFounded_of_der
#print axioms OneY.PairPTO.ACA.type_le_of_bounded

