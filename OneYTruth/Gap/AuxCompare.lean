import OneYTruth.Gap.AuxSets
import OneYTruth.Gap.HeadKit

/-! Compare a second raw program language on the same ordered numbers.
The comparison tests must be definable. This condition is needed for
internal induction, even for addition. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

open Nat.Partrec (Code)
namespace Compare

variable {M : Type} {W : ℕ → M → M → Prop}
  {Γ : Ctx N R O X} {u v w : X → N}

def Binary (B : Frame K r m N R O) (P : N → N → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {u v : X → N},
    Term Γ.num u → Term Γ.num v → Def B Γ (fun x => P (u x) (v x))

structure Other (B : Frame K r m N R O) (W : ℕ → M → M → Prop) where
  raw : Raw W
  e : N ≃ M
  lt : ∀ x y, W lessIndex (e x) (e y) ↔ B.test lessIndex x y
  zero : ∀ x, ¬W lessIndex x raw.zero
  succ : ∀ i j, ¬W lessIndex j (raw.S i) ↔ W lessIndex i j
  law : PA.PairLaw raw (PA.numbers raw)
  tests : ∀ t, Binary B (fun x y => W t (e x) (e y))

namespace Other
variable (C : Other B W) (A : SetTree.Arithmetic B.test B.sets)

theorem zero_eq : C.e A.raw.zero = C.raw.zero := by
  obtain ⟨j,t⟩ := C.e.surjective C.raw.zero
  rw [← t]
  apply congrArg C.e
  refine A.linear.trichotomous _ _ ?_ (A.zero j)
  intro l
  have z := (C.lt _ _).mpr l
  rw [t] at z
  exact C.zero _ z

theorem succ_eq (x : N) : C.e (A.raw.S x) = C.raw.S (C.e x) := by
  obtain ⟨y,t⟩ := C.e.surjective (C.raw.S (C.e x))
  rw [← t]
  apply congrArg C.e
  have k (z : N) : ¬B.test lessIndex z y ↔ B.test lessIndex x z := by
    rw [← C.lt,t,C.succ,C.lt]
  exact A.linear.trichotomous _ _ ((k _).mpr (A.lt_succ _))
    ((A.succ _ _).mpr ((k y).mp (A.linear.irrefl y)))

theorem pair_def (i : Term Γ.num u) (j : Term Γ.num v) (k : Term Γ.num w) :
    Def B Γ (fun x => C.raw.pair (C.e (u x)) (C.e (v x)) = C.e (w x)) := by
  refine ((C.tests Raw.fstIndex k i).and (C.tests Raw.sndIndex k j)).congr fun x => ?_
  simp only [C.raw.fst_graph,C.raw.snd_graph]
  constructor
  · rintro ⟨l,r⟩
    rw [l,r,C.raw.pair_unpair]
  intro l
  rw [← l,C.raw.left_pair,C.raw.right_pair]
  exact ⟨rfl,rfl⟩

variable [Nonempty N] [Nonempty O] [LinearOrder O] (h : Good B S)

omit [Nonempty O] [LinearOrder O] in
theorem paired (c : Code) (i : Term Γ.num u) (j : Term Γ.num v) (k : Term Γ.num w) :
    Def B Γ (fun x => C.raw.run c (C.raw.pair (C.e (u x)) (C.e (v x))) (C.e (w x))) := by
  have d : Def B Γ (fun x => ∃ a, C.raw.pair (C.e (u x)) (C.e (v x)) = C.e a ∧
      W (Raw.runIndex c) (C.e a) (C.e (w x))) := by
    refine exN ?_
    intro Y Δ π m a l
    exact (C.pair_def (m.num i) (m.num j) l).and (C.tests _ l (m.num k))
  refine d.congr fun x => ?_
  simp only [C.raw.graph]
  constructor
  · rintro ⟨a,l,v⟩
    rwa [l]
  obtain ⟨a,l⟩ := C.e.surjective (C.raw.pair (C.e (u x)) (C.e (v x)))
  intro t
  exact ⟨a,l.symm,by rwa [l]⟩

include h
omit [Nonempty N] in
theorem source (c : Code) (i : Term Γ.num u) (j : Term Γ.num v) (k : Term Γ.num w) :
    Def B Γ (fun x => A.raw.run c (A.raw.pair (u x) (v x)) (w x)) := by
  have d : SetTree.Def A (ground B Γ) (fun x => ∃ a, A.raw.pair (u x) (v x) = a ∧
      B.test (Raw.runIndex c) a (w x)) := by
    refine SetTree.exN ?_
    intro Y Δ π m a l
    exact (SetTree.Def.pair A (m.num i) (m.num j) l).and (SetTree.Def.rel A _ l (m.num k))
  exact (arithmetic h d).congr fun _ => by simp [A.raw.graph]

theorem both (c : Code) (x : N) :
    B.sets (fun i => ∀ y, A.raw.run c (A.raw.pair x i) y →
      C.raw.run c (C.raw.pair (C.e x) (C.e i)) (C.e y)) := by
  refine close h ?_
  intro X Γ i k
  refine allN ?_
  intro Y Δ π m y l
  exact (source A h c (Term.const x) (m.num k) l).imp
    (C.paired c (Term.const x) (m.num k) l)

#print axioms both
end Other
end Compare
end OmegaY.PTO.Gap.Aux
