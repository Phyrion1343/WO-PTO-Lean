import OneYTruth.OmegaPTO.FormulaLaws
import OneYTruth.OmegaPTO.Clique
import Mathlib.Logic.Denumerable

/-! Exact standard meaning of the two-sorted sentence. The set domain
remains arbitrary in the standard-number audit theorem. Only the full
set domain turns its induction assertion into external well-foundedness. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Second Keys

variable {X : Type} [LinearOrder X] {K r : Nat} {L E : Nat → Prop} {e : Nat ≃ X}

def Encodes (K r : Nat) (L E : Nat → Prop) :=
  ∃ (X : Type) (_ : LinearOrder X) (e : Nat ≃ X) (W : Bands K r X),
    Names e L ∧ Table K e E W.R

theorem laws_iff : (std K r L E).Laws ↔ Encodes K r L E := by
  constructor
  · intro h
    classical
    let rel := language standard K r L E 0
    letI : IsStrictTotalOrder Nat rel := {
      irrefl := h.irrefl
      trans := h.trans
      trichotomous := fun x y l u => ((h.total x y).resolve_left l).resolve_right u }
    let o := linearOrderOfSTO rel
    have names : @Names Nat o (Equiv.refl Nat) L := by
      intro x y
      exact (iff_of_eq (congrFun (congrFun (order_nat (K:=K) (r:=r) (L:=L) (E:=E)) x) y)).symm
    obtain ⟨W,table⟩ := @bands_of_laws Nat o K r L E (Equiv.refl Nat) names h
    exact ⟨Nat,o,Equiv.refl Nat,W,names,table⟩
  · rintro ⟨X,o,e,W,a,t⟩
    exact laws_of_bands a W t

theorem reflection_nat (D : (Nat → Prop) → Prop) (ρ : Nat → Nat)
    (η : Nat → Nat → Prop) (K r : Nat) :
    (reflection K r).Real standard D ρ η ↔
    ∃ L, D L ∧ ∃ E, D E ∧ Encodes K r L E ∧ Induct D (fun x y => L (Nat.pair x y)) := by
  rw [reflection_raw Raw.standardModel]
  have eq (L : Nat → Prop) : decode standard L = fun x y => L (Nat.pair x y) :=
    funext fun x => funext fun y => propext (decode_eq Raw.standardModel L x y)
  simp only [eq,← laws_iff,std]

theorem read_induction (a : Names e L) :
    Induct (fun _ => True) (fun x y => L (Nat.pair x y)) ↔ WellFoundedLT X := by
  constructor
  · intro h
    have acc : ∀ i, Acc ((· < ·) : X → X → Prop) (e i) := by
      refine h (fun i => Acc ((· < ·) : X → X → Prop) (e i)) trivial ?_
      intro i ih
      refine Acc.intro _ fun y l => ?_
      obtain ⟨j,rfl⟩ := e.surjective y
      exact ih j ((a _ _).mpr l)
    refine ⟨⟨fun x => ?_⟩⟩
    obtain ⟨i,rfl⟩ := e.surjective x
    exact acc i
  · intro w q _ step i
    have h : WellFounded (fun x y => L (Nat.pair x y)) := by
      rw [show (fun x y => L (Nat.pair x y)) = InvImage (· < ·) e from
        funext fun x => funext fun y => propext (a x y)]
      exact InvImage.wf e wellFounded_lt
    exact h.induction i step

def orderSet (e : Nat ≃ X) (v : Nat) := e v.unpair.1 < e v.unpair.2
def atomSet (e : Nat ≃ X) (W : Bands K r X) (v : Nat) :=
  W.R v.unpair.1.unpair.1 (key e K v.unpair.1.unpair.2)
    (e v.unpair.2.unpair.1) (e v.unpair.2.unpair.2)

theorem names_order (e : Nat ≃ X) : Names e (orderSet e) := by
  intro x y
  simp [orderSet]

theorem names_table (e : Nat ≃ X) (W : Bands K r X) : Table K e (atomSet e W) W.R := by
  intro k p x y
  simp [atomSet]

theorem infinite (W : Bands K (r+1) X) : Infinite X := by
  classical
  constructor
  intro h
  letI := Fintype.ofFinite X
  obtain ⟨f,s,_⟩ := W.clique (Fintype.card X + 1)
  have l := Fintype.card_le_of_injective _ s.injective
  rw [Fintype.card_fin] at l
  omega

theorem reflection_full (ρ : Nat → Nat) (η : Nat → Nat → Prop) (K n : Nat) :
    (scheme K n).Real standard (fun _ => True) ρ η ↔ HasBands K (n+1) := by
  rw [scheme,reflection_nat]
  constructor
  · rintro ⟨L,_,E,_,⟨X,o,e,W,a,t⟩,ti⟩
    exact ⟨X,o,⟨e.symm,e.symm.injective⟩,(read_induction a).mp ti,⟨W⟩⟩
  · rintro ⟨X,o,c,w,⟨W⟩⟩
    letI := infinite W
    obtain ⟨e⟩ : Nonempty (Nat ≃ X) := inferInstance
    exact ⟨orderSet e,trivial,atomSet e W,trivial,
      ⟨X,o,e,W,names_order e,names_table e W⟩,(read_induction (names_order e)).mpr w⟩

end OmegaY.PTO.Sentence

#print axioms OmegaY.PTO.Sentence.reflection_nat
#print axioms OmegaY.PTO.Sentence.reflection_full
