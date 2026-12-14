import OneYTruth.Gap.AuxFree
import OneYTruth.Gap.AuxNormalize
import OneYTruth.Gap.SetTreeDef

/-! Decode the foundation of the auxiliary calculus in normalized models.
In particular full second-order comprehension is derived from expanded
comprehension, not a separate semantic assumption. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

theorem F.numbers_free (p : Formula) (X : ℕ) :
    (numbers p : F K r m).free .set X ↔ p.free true X := by
  induction p <;> simp_all [numbers,ex,neg,bot,both,free,Atom.used,Formula.free]

structure Good (B : Frame K r m N R O) (S : Signature K r m) [LinearOrder O] : Prop where
  sat : Satisfies B (theory S)
  n : ∀ x y, B.eqN x y ↔ x = y
  o : ∀ x y, B.eqO x y ↔ x = y
  lt : ∀ x y, B.lt x y ↔ x < y

theorem Models.good {S : Signature K r m} {B : Named K r m} (s : Models B (theory S)) :
    letI := s.lawful.order
    Good s.lawful.norm S := by
  letI := s.lawful.order
  exact ⟨s.normalize,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

namespace Good
variable {S : Signature K r m} {B : Frame K r m N R O} [LinearOrder O] (h : Good B S)
include h

theorem comp (v : Val N R O) (x X : ℕ) (p : F K r m) (f : ¬p.free .set X) :
    B.sets (fun n => B.holds {v with num := update v.num x n} p) := by
  have e := h.sat _ (Axiom.comprehension x X p f) v
  rw [F.compre,F.ex_set] at e
  obtain ⟨a,q⟩ := e
  refine ⟨a,funext fun n => propext ?_⟩
  have l := (F.holds_iff _ _ _ _).mp (q n)
  have u := F.fresh_set B {v with num := update v.num x n} a f
  simpa only [Frame.holds,Frame.atom,update_self,Frame.read] using l.trans u

theorem truth (p : Formula) (hp : numberTruth p) : B.valid (F.numbers p) :=
  h.sat _ (Axiom.arithmetic hp)

variable [Nonempty O]

theorem setInd : Valid B.test B.sets (inductionOn lessIndex) :=
  (B.valid_numbers h.n _).mp (h.sat _ Axiom.natInd)

theorem full : SetTree.Full B.test B.sets := by
  intro p x X f σ η a
  choose r hr using a
  have e : B.read ∘ r = η := funext hr
  let v : Val N R O := ⟨σ,r,fun _ => Classical.arbitrary O⟩
  have m := h.comp v x X (F.numbers p) (mt (F.numbers_free p X).mp f)
  refine ⟨_,m,Formula.real_all _ _ |>.mpr fun n => ?_⟩
  have u := B.numbers h.n p {v with num := update σ x n}
  change B.holds {v with num := update σ x n} _ ↔
    p.Real B.test B.sets (update σ x n) (B.read ∘ r) at u
  rw [e] at u
  simp only [Formula.Real,Formula.real_imp,update_self,Formula.real_updateSet f]
  exact ⟨u.mp,u.mpr⟩

theorem base [Nonempty R] : ModelOf paBase B.test B.sets := by
  refine ⟨⟨_,B.admits (Classical.arbitrary R)⟩,?_⟩
  intro p t
  cases t with
  | number a => exact (B.valid_numbers h.n _).mp (h.truth _ (pa_correct _ a))
  | induction => exact h.setInd
  | comp _ f => exact h.full _ _ _ f

theorem arithmetic [Nonempty R] [Nonempty N] : Nonempty (SetTree.Arithmetic B.test B.sets) :=
  SetTree.arithmetic h.base h.full

end Good
#print axioms Models.good
#print axioms Good.comp
#print axioms Good.arithmetic
end OmegaY.PTO.Gap.Aux
