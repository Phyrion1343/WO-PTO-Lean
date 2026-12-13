import OneYTruth.OmegaPTO.Transport
import OneYTruth.PairPTO.Canonical

/-! Project every positive arity to the original 1-Y reflection pair.
A finite key H is read as (H,⊤,...,⊤). -/
namespace OmegaY.PTO
open Keys OneY.PairPTO OneY.RootIndexed Ordinal
open scoped Ordinal

variable {X : Type} [LinearOrder X] {K r n : Nat}

def axis (K : Nat) (x : X) : Key (K+1) X := headKey x (high K X)
def axisTerm (K : Nat) (a : Fin n) : Template (K+1) n :=
  Fin.cons (some a) (fun _ => none)

omit [LinearOrder X] in
theorem axis_eq (K : Nat) (a : Fin n) (f : Fin n → X) :
    eval (axisTerm K a) f = axis K (f a) := by
  funext i
  cases i using Fin.cases <;> simp [axisTerm,axis,eval,headKey,high]

theorem axis_fits (K : Nat) (x y : X) : Fits (axis K x) y ↔ x ≤ y := by
  constructor
  · intro h
    exact h.2 0 x (by simp [axis,headKey])
  · intro l
    constructor
    · intro i j e
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact le_rfl
      · simp [axis,headKey,high]
      · exact (Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos _) e)).elim
      · simp [axis,headKey,high]
    · intro i z e
      cases i using Fin.cases
      · simp [axis,headKey] at e; exact e ▸ l
      · simp [axis,headKey,high] at e

def Bands.project (W : Bands (K+1) r X) : Pair r ((· < ·) : X → X → Prop) where
  rel j i := W.R j (axis K i)
  left := W.p
  right := W.E
  ordered := W.lt
  shape := by
    intro k i x y h
    obtain ⟨l,f,o⟩ := W.valid h
    exact ⟨l,eq_or_lt_of_le ((axis_fits K i x).mp f),o⟩
  weaken := by
    intro k i j x y l h
    exact W.weaken h ((axis_fits K i x).mpr (l.le.trans
      ((axis_fits K j x).mp (W.valid h).2.1))) (headKey_lt l _ _).le
  initial := fun i l => W.start l ((axis_fits K _ _).mpr le_rfl)
  reflect := by
    intro G cut k p u f needs hc hf _ b paid valid adm holds
    let v := fun i : Fin G.size => f i.val
    have m : StrictMono v := fun _ j l => hf.ordered _ _ l j.isLt
    obtain ⟨g,gs,gb,fix,inn,ends⟩ := W.reflect v ⟨cut,hc⟩ m (fun i => b i i.isLt) paid
    let out (i : Nat) := if l : i < G.size then g ⟨i,l⟩ else f i
    have eq (i : Nat) (l : i < G.size) : out i = g ⟨i,l⟩ := dif_pos l
    refine ⟨out,⟨fun _ _ => trivial,?_,?_⟩,?_,?_,?_⟩
    · intro i j ij jn
      rw [eq i (by omega),eq j jn]
      exact gs ij
    · intro d hd
      obtain ⟨le,lt,h⟩ := G.valid d hd
      have ex := inn d.layer (axisTerm K ⟨d.root,by omega⟩)
        ⟨d.parent,by omega⟩ ⟨d.child,h⟩
      rw [axis_eq,axis_eq] at ex
      unfold Atom.Holds
      rw [eq d.root (by omega),eq d.parent (by omega),eq d.child h]
      exact ex (hf.relations d hd)
    · intro i l
      exact (eq i (l.trans hc)).trans (fix _ l)
    · intro i l
      rw [eq i l]
      exact gb _
    · intro d hd
      obtain ⟨le,h⟩ := valid d hd
      have ex := ends d.layer (axisTerm K ⟨d.root,by omega⟩) ⟨d.parent,h⟩
      rw [axis_eq,axis_eq] at ex
      unfold TopAtom.Holds
      rw [eq d.root (by omega),eq d.parent h]
      apply ex _ (holds d hd)
      rcases adm d hd with l|⟨e,_,l⟩
      · exact .inl l
      · exact .inr ⟨e,headKey_lt l _ _⟩

variable [WellFoundedLT X]

theorem Bands.fixed (W : Bands (K+1) (r+1) X) :
    ω ^ typein ((· < ·) : X → X → Prop) W.p = typein ((· < ·) : X → X → Prop) W.p :=
  W.project.fixed (W.project.initial r (Nat.lt_succ_self r))

theorem Bands.pair_bound (W : Bands (K+1) r X) :
    kappa r ≤ type ((· < ·) : X → X → Prop) := kappa_minimal W.project

end OmegaY.PTO
#print axioms OmegaY.PTO.Bands.fixed
#print axioms OmegaY.PTO.Bands.pair_bound
