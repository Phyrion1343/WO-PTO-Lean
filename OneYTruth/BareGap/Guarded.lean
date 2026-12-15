import OneYTruth.BareGap.Small
import OneYTruth.Gap.AuxJoint

/-! Ordinal bounding and guarded equations over the base. No induction
on the auxiliary order is built into this intermediate theory. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

inductive StepAx (S : Signature K r m) : F K r m → Prop where
  | basic {p} : BaseAx p → StepAx S p
  | bounded (n x y : ℕ) (p : F K r m) : x ≠ y → ¬p.free .ord y → StepAx S (F.bound n x y p)
  | recurs (i : Fin r) : StepAx S (F.recursion i (S.body i))

def stepTheory (S : Signature K r m) : Theory K r m := {p | StepAx S p}

structure StepModel (B : Frame K r m N R O) (S : Signature K r m) [LinearOrder O] :
    Prop extends Normal B where
  axioms : Satisfies B (stepTheory S)
  o : ∀ x y, B.eqO x y ↔ x = y
  lt : ∀ x y, B.lt x y ↔ x < y

theorem forget {B : Named K r m} {S : Signature K r m} (s : Models B (stepTheory S)) :
    Models B (baseTheory K r m) := fun _ q => s _ (StepAx.basic q)

theorem normalized {B : Named K r m} {S : Signature K r m} (s : Models B (stepTheory S)) :
    letI := (lawful (forget s)).order
    StepModel (lawful (forget s)).norm S := by
  letI := (lawful (forget s)).order
  exact ⟨normalize (forget s),fun p h => ((lawful (forget s)).valid p).mpr (s p h),
    fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

namespace StepModel
variable {S : Signature K r m} {B : Frame K r m N R O} [LinearOrder O] (h : StepModel B S)
include h

theorem bound (v : Val N R O) (n x : ℕ) (p : F K r m) (P : N → O → Prop)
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


omit h in
theorem recursion {S : Signature K r (m+1)} {B : Frame K r (m+1) N R O}
    (h : StepModel B S) (i : Fin r) (t : Keys K O) (a : Args (m+1) N R O) :
    B.rel i t a ↔ B.legal t ∧ (B.mask i t).holds (a.put t) (S.body i) := by
  have e := h.axioms _ (StepAx.recurs i) (a.put t)
  rw [F.recursion,F.holds_iff,F.holds_both,Frame.holds,Frame.atom,Frame.holds,Frame.atom,
    Frame.guard _ _ _ _ (S.clean _),Args.put_params,Args.put_keys] at e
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
#print axioms StepModel.recursion
#print axioms StepModel.bound
end OmegaY.PTO.Gap.Aux.Joint
