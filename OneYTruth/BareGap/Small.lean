import OneYTruth.Gap.AuxGround

/-! No ordinal induction, ordinal bounding or recursion scheme is included
in the shared mathematical base. The spare ordered sort lets us use
the existing equality quotient for names without changing real names. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

open F

inductive BaseAx : F K r m → Prop where
  | law {p} : Law p → BaseAx p
  | arithmetic {p} : numberTruth p → BaseAx (numbers p)
  | natInd : BaseAx (numbers (inductionOn lessIndex))
  | comprehension (x X : ℕ) (p : F K r m) : ¬p.free .set X → BaseAx (compre x X p)

def baseTheory (K r m : ℕ) : Theory K r m := {p | BaseAx p}

theorem lawful {B : Named K r m} (q : Models B (baseTheory K r m)) : Lawful B := by
  have l {p} (h : Law p) : B.valid p := q _ (BaseAx.law h)
  refine ⟨⟨fun x => l (.nrefl x) Val.ident,fun {x y} => l (.nsym x y) Val.ident,
    fun {x y z} => l (.ntrans x y z) Val.ident⟩,?_,?_,
    ⟨fun x => l (.orefl x) Val.ident,fun {x y} => l (.osym x y) Val.ident,
    fun {x y z} => l (.otrans x y z) Val.ident⟩,?_,fun x => l (.irrefl x) Val.ident,
    fun x y z => l (.trans x y z) Val.ident,?_,?_,?_⟩
  · intro t x y z w e f
    exact (F.holds_iff _ _ _ _).mp (l (.test t x y z w) Val.ident e f)
  · intro x y X e
    exact (F.holds_iff _ _ _ _).mp (l (.mem x y X) Val.ident e)
  · intro x y z w e f
    exact (F.holds_iff _ _ _ _).mp (l (.below x y z w) Val.ident e f)
  · intro x y
    have h := l (.trichotomy x y) Val.ident
    rw [F.either_real,F.either_real] at h
    exact h
  · intro x
    have h := l (.later x (x+1) (by omega)) Val.ident
    rw [F.ex_ord] at h
    simpa [Frame.holds,Frame.atom,Val.ident] using h
  · intro j u v a b er eo en ep
    have h := l (.calls j u v a b er) Val.ident
    simp only [F.congrCall,Frame.holds,F.bundle_real,F.holds_iff] at h
    exact h eo en ep

structure Normal (B : Frame K r m N R O) : Prop where
  sat : Satisfies B (baseTheory K r m)
  n : ∀ x y, B.eqN x y ↔ x = y

theorem normalize {B : Named K r m} (q : Models B (baseTheory K r m)) :
    Normal (lawful q).norm :=
  ⟨fun p h => ((lawful q).valid p).mpr (q p h),fun _ _ => Iff.rfl⟩

namespace Normal
variable {B : Frame K r m N R O} (h : Normal B)
include h
theorem comp (v : Val N R O) (x X : ℕ) (p : F K r m) (f : ¬p.free .set X) :
    B.sets (fun n => B.holds {v with num := update v.num x n} p) := by
  have e := h.sat _ (BaseAx.comprehension x X p f) v
  rw [F.compre,F.ex_set] at e
  obtain ⟨a,q⟩ := e
  refine ⟨a,funext fun n => propext ?_⟩
  have l := (F.holds_iff _ _ _ _).mp (q n)
  have u := F.fresh_set B {v with num := update v.num x n} a f
  simpa only [Frame.holds,Frame.atom,update_self,Frame.read] using l.trans u

theorem truth (p : Formula) (hp : numberTruth p) : B.valid (F.numbers p) :=
  h.sat _ (BaseAx.arithmetic hp)

variable [Nonempty O]

theorem setInd : Valid B.test B.sets (inductionOn lessIndex) :=
  (B.valid_numbers h.n _).mp (h.sat _ BaseAx.natInd)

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


theorem plain [LinearOrder O] : Plain B := ⟨h.n,h.comp⟩
end Normal
#print axioms normalize
#print axioms Normal.arithmetic
end OmegaY.PTO.Gap.Aux.Joint
