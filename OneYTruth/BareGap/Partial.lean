import OneYTruth.BareGap.Small
import OneYTruth.Gap.AuxJoint

/-! Partial guarded equations. Every parameter tuple has arbitrarily late stages.
A single positive instance licenses the equation for all tuples at its stage. -/
namespace OmegaY.PTO.Gap.Aux.Joint.Sparse
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}


def seed (i : Fin r) : F 0 r m := .atom (.call i (keys 0)
  ⟨fun x => m+x.val,fun x => m+x.val,fun x => m+1+x.val⟩)

def updateAt (i : Fin r) (p : F 0 r m) := F.recursion i p

def again (i : Fin r) (p : F 0 r m) : F 0 r m :=
  F.ex .ord 0 ((F.atom (.below (m+1) 0)).both (updateAt i p))

inductive StepAx (S : Signature 0 r m) : F 0 r m → Prop where
  | basic {p} : BaseAx p → StepAx S p
  | bounded (n x y : ℕ) (p : F 0 r m) : x ≠ y → ¬p.free .ord y → StepAx S (F.bound n x y p)
  | supplied (i : Fin r) : StepAx S ((seed i).imp (updateAt i (S.body i)))
  | repeatAt (i : Fin r) : StepAx S (again i (S.body i))

def stepTheory (S : Signature 0 r m) : Theory 0 r m := {p | StepAx S p}

structure StepModel (B : Frame 0 r m N R O) (S : Signature 0 r m) [LinearOrder O] :
    Prop extends Normal B where
  axioms : Satisfies B (stepTheory S)
  o : ∀ x y, B.eqO x y ↔ x = y
  lt : ∀ x y, B.lt x y ↔ x < y

theorem forget {B : Named 0 r m} {S : Signature 0 r m} (s : Models B (stepTheory S)) :
    Models B (baseTheory 0 r m) := fun _ q => s _ (StepAx.basic q)

theorem normalized {B : Named 0 r m} {S : Signature 0 r m} (s : Models B (stepTheory S)) :
    letI := (lawful (forget s)).order
    StepModel (lawful (forget s)).norm S := by
  letI := (lawful (forget s)).order
  exact ⟨normalize (forget s),fun p h => ((lawful (forget s)).valid p).mpr (s p h),
    fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

namespace StepModel
variable {S : Signature 0 r m} {B : Frame 0 r m N R O} [LinearOrder O] (h : StepModel B S)
include h

theorem bound (v : Val N R O) (n x : ℕ) (p : F 0 r m) (P : N → O → Prop)
    (e : ∀ i a, B.holds {v with num := update v.num n i, ord := update v.ord x a} p ↔ P i a)
    (given : ∀ i, ∃ a, P i a) : ∃ b, ∀ i, ∃ a, a < b ∧ P i a := by
  obtain ⟨y,ne,f⟩ := p.fresh .ord x
  have t := h.axioms _ (StepAx.bounded n x y p ne f) v
  have l : ∀ i a b, B.holds {v with num := update v.num n i, ord := update (update v.ord y a) x b} p ↔ P i b :=
    fun i a b => (F.skip {v with num := update v.num n i} _ ne f _ _).trans (e _ _)
  simp only [F.bound,Frame.holds,F.ex_ord,F.holds_both,Frame.atom,update_self,
    update_of_ne ne.symm,l,h.lt,e] at t
  exact t given

theorem later (v : Val N R O) (a : O) : ∃ b, a < b := by
  have e := h.sat _ (BaseAx.law (Law.later 0 1 (by decide))) {v with ord := fun _ => a}
  simpa [F.ex_ord,Frame.holds,Frame.atom,h.lt] using e


def active (B : Frame 0 r m N R O) (i : Fin r) (a : O) := ∃ z, B.rel i (fun _ => a) z

omit h in
theorem read {S : Signature 0 r (m+1)} {B : Frame 0 r (m+1) N R O}
    (i : Fin r) (v : Val N R O) (a : Args (m+1) N R O) (b : O)
    (em : v.arg (params 0 (m+1)) = a) (et : v.ord ∘ keys 0 = fun _ => b)
    (e : B.holds v (updateAt i (S.body i))) :
    B.rel i (fun _ => b) a ↔ B.legal (fun _ => b) ∧
      (B.mask i (fun _ => b)).holds v (S.body i) := by
  rw [updateAt,F.recursion,F.holds_iff,F.holds_both,Frame.holds,Frame.atom,Frame.holds,Frame.atom,
    Frame.guard _ _ _ _ (S.clean _),em,et] at e
  exact e

theorem diagonal (a : O) : B.legal (fun _ => a) :=
  fun _ _ _ => .inr ((h.o _ _).mpr rfl)

theorem diag_prior (a b : O) : B.earlier (fun _ => a) (fun _ => b) ↔ a < b := by
  constructor
  · rintro ⟨_,_,e⟩
    exact (h.lt _ _).mp e
  exact fun e => ⟨0,fun j l => (Fin.not_lt_zero j l).elim,(h.lt _ _).mpr e⟩

theorem mask_eq (i : Fin r) (a b : O) (u : Args m N R O) :
    (B.mask i (fun _ => a)).rel i (fun _ => b) u ↔ b < a ∧ B.rel i (fun _ => b) u := by
  simp only [Frame.mask,if_true,h.diag_prior,h.diagonal,true_and]

end StepModel
#print axioms normalized

#print axioms StepModel.bound
end OmegaY.PTO.Gap.Aux.Joint.Sparse
