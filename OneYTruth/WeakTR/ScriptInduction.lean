import OneYTruth.WeakTR.Coding
import OneYTruth.WeakTR.Guard
import OneYTruth.WeakTR.ScriptPR

/-! In a Henkin arithmetic, failure of induction along the actual program yields a real-coded path of native numerical steps. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Calibration ACA ACA.Second
namespace Script
open KB Encodable
variable {m p q t i j : ℕ}


variable {N R O : Type} {B : Source.Structure N R O} {P : N → Prop}
  {W : ℕ → N → N → Prop}

def Path (B : Source.Structure N R O) (A : Source.Numbers B) (m : ℕ) (f : N → N) :=
  (∃ u : R, ∀ i j, B.mem (A.raw.pair i j) u ↔ f i = j) ∧
  (∃ n, B.test (initIndex m) n (f A.raw.zero)) ∧
  ∀ i, B.test moveIndex (f i) (f (A.raw.S i))

variable [Nonempty N]

theorem bridge [LinearOrder N] [Zero N] (h : Transfer standard W P) (D : DefArithmetic W P)
    (less : W lessIndex = (· < ·)) (m : ℕ) :
    (¬∃ n, ∃ f : N → N, DefFn W P f ∧ W (initIndex m) n (f 0) ∧
      ∀ i, W moveIndex (f i) (f (D.S i))) ↔
      Geo.TI D.model (W (indexOf (History.program m).index)) := by
  have e : standard (indexOf (History.program m).index) = (machine m).lt := by
    rw [standard_index,program_eq]
    rfl
  obtain ⟨M,a,b,c,d⟩ := h.machine (machine m) D standard_less less e (standard_init m)
    standard_move (Primrec.const 0) (sub_pr m) (child_pr m) (digit_pr m) (state_pr m)
  rw [← b,← a.bridge_ti]
  unfold Geo.Terminates
  rw [c,d]
  exact not_congr (exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr eq_comm Iff.rfl))

theorem real_graph (A : Source.Numbers B) (p : B.sets P) {f : N → N}
    (d : DefFn B.test P f) :
    ∃ u : R, ∀ i j, B.mem (A.raw.pair i j) u ↔ f i = j := by
  have left : DefFn B.test P A.raw.left := by
    have g := Definable₂.rel B.test P Raw.fstIndex
    rwa [show B.test Raw.fstIndex = fun i j => A.raw.left i = j from
      funext fun i => funext fun j => propext ((A.raw.fst_graph _ _).trans eq_comm)] at g
  have right : DefFn B.test P A.raw.right := by
    have g := Definable₂.rel B.test P Raw.sndIndex
    rwa [show B.test Raw.sndIndex = fun i j => A.raw.right i = j from
      funext fun i => funext fun j => propext ((A.raw.snd_graph _ _).trans eq_comm)] at g
  obtain ⟨u,h⟩ := A.model.closed p (d.pre left right)
  refine ⟨u,fun i j => ?_⟩
  change B.read u _ ↔ _
  rw [h]
  simp [A.raw.left_pair,A.raw.right_pair]

theorem induct (A : Source.Numbers B) (h : ModelOf numberTruth B.test B.sets)
    (t : ∀ f, ¬Path B A m f) :
    Induct B.sets (B.test (indexOf (History.program m).index)) := by
  intro p a
  obtain ⟨l,z,o,⟨D⟩⟩ := (h.transfer p).arithmetic standard_less (h.ti_with a)
  have zero : (0 : N) = A.raw.zero := by
    apply le_antisymm (D.zero _)
    apply le_of_not_gt
    rw [← show B.test lessIndex 0 A.raw.zero ↔ 0 < A.raw.zero by rw [o]]
    exact A.zero _
  have succ : D.S = A.raw.S := by
    funext i
    have e (j : N) : A.raw.S i ≤ j ↔ i < j := by
      have a := A.succ i j
      rw [o] at a
      exact not_lt.symm.trans a
    exact le_antisymm ((D.next _ _).mpr ((e _).mp le_rfl))
      ((e _).mpr ((D.next _ _).mp le_rfl))
  refine (bridge (h.transfer p) D o m).mp ?_ p (Definable.predicate _ _)
  rintro ⟨n,f,d,u,v⟩
  rw [zero] at u
  rw [succ] at v
  exact t f ⟨real_graph A a d,⟨n,u⟩,v⟩

/-- No common class for different m is required. -/
def Stops (m : ℕ) :=
  ∀ {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O]
    (B : Source.Structure N R O) (_ : Source.Model true B)
    (_ : ModelOf numberTruth B.test B.sets) (A : Source.Numbers B) (f : N → N),
    ¬Path B A m f

theorem bound (k : ∀ m, Stops m) : rho point ≤ Source.pto true := by
  apply Source.family_bound
  intro m
  apply Source.temporary
  intro N R O _ _ _ B s h
  obtain ⟨A⟩ := s.arithmetic
  exact induct A h (k m B s h A)

#print axioms induct
#print axioms bound
end Script

end OneY.WeakTR
