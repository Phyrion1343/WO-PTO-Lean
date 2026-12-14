import OneYTruth.Gap.GOneCalcSlice
import OneYTruth.Gap.GOneCalcSentence

/-! Reading a label and projecting its induction to a single block.
The three predicates joined below belong to the same Henkin domain. -/
namespace OmegaY.PTO.Gap.GOneCalc
open OneY.PairPTO OneY.PairPTO.ACA PairClause Transfer PlanLanguage Geo Raw Function
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

open Second
variable {D : (N → Prop) → Prop} {L E : N → Prop}

theorem pair_unique (A B : Raw W) : A.pair = B.pair := by
  funext x y
  have h : B.left (A.pair x y) = x := ((B.fst_graph _ _).mp
    ((A.fst_graph _ _).mpr (A.left_pair _ _).symm)).symm
  have k : B.right (A.pair x y) = y := ((B.snd_graph _ _).mp
    ((A.snd_graph _ _).mpr (A.right_pair _ _).symm)).symm
  exact (B.pair_unpair _).symm.trans (by rw [h,k])

def label [LinearOrder N] [Zero N] (R : RawModel W) (r : N)
    (hl : Ad R.M L) (he : Ad R.M E) (b : Laws (reading R.toRaw r L E)) :
    Label R.M where
  L := Sentence.decode W L
  layer := fun k => ¬ W lessIndex r k
  R := (reading R.toRaw r L E).R
  order_def := by
    intro f g df dg
    apply (hl.subst (df.pair dg)).of_eq
    intro i
    rw [← R.p]
    exact (Sentence.decode_eq R.toRaw L _ _).symm
  atom_def := by
    intro f g h j df dg dh dj
    apply (he.subst ((df.pair dg).pair (dh.pair dj))).of_eq
    intro i
    rw [← R.p]
    exact (Sentence.decode_eq R.toRaw E _ _).symm
  trans := b.trans
  seed := b.seed
  weaken := b.weaken
  reflect := by
    let B := reading R.toRaw r L E
    have lt : language W r L E 2 = (· < ·) := R.less
    have pos : B.val = R.M.atIndex := funext fun _ => funext fun _ => R.get _ _
    have ax := b.reflect
    change B.ImpliesReflect at ax
    simp only [Reading.ImpliesReflect,Reading.Inc,Reading.Low,Reading.Keep,Reading.End,lt,pos] at ax
    exact fun n c K θ β f hc inc low paid => ax n c K θ β f _ hc rfl inc low paid

def Plans (W : ℕ → N → N → Prop) (i : ℕ) :=
  ∀ (P : N → Prop), Transfer standard W P → ∀ [_o : LinearOrder N] [_z : Zero N]
    (R : RawModel W) (r : N), ∃ B : Plan N, B.Internal R.M ∧
    B.Valid R.M.S R.M.atIndex (fun x y => W i (R.pair r x) y) (fun k => ¬ W lessIndex r k)

theorem read_blocks [Nonempty N] (m : ModelOf numberTruth W D) (v : Valid W D statement)
    (S : Raw W) (i : ℕ) (h : Plans W i) (r : N) :
    Induct D (fun x y => W i (S.pair r x) y) := by
  intro A ha
  let ρ := fun _ : ℕ => r
  obtain ⟨L,l,E,e,b,w⟩ := (real_statement S).mp (v ρ (fun _ => A) (fun _ => ha)) r
  obtain ⟨P,p,dL,dE,dA⟩ := join (m.transfer (fun _ => False)) m.base l e ha
  obtain ⟨J,ord,z,s,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw J ord z s pred (m.ti_with p)
  have lift {X : N → Prop} (d : Definable W P X) : Ad R.M X := by
    unfold Ad
    rwa [eq]
  obtain ⟨B,internal,cert⟩ := h P (m.transfer P) R r
  rw [pair_unique S R.toRaw]
  have b' : Laws (reading R.toRaw r L E) := (read_clauses _ ρ).mp
    ((read_clauses _ ρ).mpr b)
  exact internal.pullback (W := label R r (lift dL) (lift dE) b') cert
    (fun _ h => w _ (m.closed p (eq ▸ h))) _ (lift dA)

#print axioms read_blocks
end OmegaY.PTO.Gap.GOneCalc
