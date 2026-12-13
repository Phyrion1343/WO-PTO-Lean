import OneYTruth.ACA.RawModel
import OneYTruth.ACA.GeoArithmetic
import OneYTruth.ACA.Models

namespace OneY.PairPTO.ACA
open Geo Raw Transfer
namespace RawModel

def full : Model Nat where
  set _ := True
  fn _ := True
  S := Nat.succ
  zero := Nat.zero_le
  next _ _ := Iff.rfl
  ind _ h s := Nat.rec h s
  ident := trivial
  const _ := trivial
  succ _ := trivial
  comp _ _ := trivial
  subst _ _ := trivial
  conj _ _ := trivial
  neg _ := trivial
  le _ _ := trivial
  proj _ := trivial
  graph _ := trivial
  pair := Nat.pair
  left i := i.unpair.1
  right i := i.unpair.2
  pair_fn _ _ := trivial
  left_fn := trivial
  right_fn := trivial
  fst := by simp
  snd := by simp
  atIndex c i := Raw.standardModel.lookup (Nat.pair c i)
  index_fn _ _ := trivial
  append := by
    have h := Raw.standardModel.append
    rw [standard_less] at h
    exact h

def standardModel : RawModel standard where
  toRaw := Raw.standardModel
  M := full
  z := rfl
  s := rfl
  p := rfl
  less := standard_less
  run_def _ := fun _ _ => trivial
  relation _ := fun _ _ => trivial
  fl := rfl
  fr := rfl
  get _ _ := rfl

variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop} {P : N → Prop}

theorem of_raw (R : Raw W) (ord : IsStrictTotalOrder N (W lessIndex))
    (zero : ∀ x, ¬W lessIndex x R.zero)
    (succ : ∀ i j, ¬W lessIndex j (R.S i) ↔ W lessIndex i j)
    (pred : ∀ i, i = R.zero ∨ ∃ j, R.S j = i)
    (ti : Induct (Definable W P) (W lessIndex)) :
    ∃ (_ : LinearOrder N) (_ : Zero N) (A : RawModel W), A.M.set = Definable W P := by
  classical
  letI := linearOrderOfSTO (W lessIndex)
  letI : Zero N := ⟨R.zero⟩
  have order_eq : W lessIndex = (· < ·) := rfl
  have next (i j : N) : R.S i ≤ j ↔ i < j :=
    (not_lt (a := j) (b := R.S i)).symm.trans (succ i j)
  have lt : Definable₂ W P (· < ·) := Definable₂.rel W P lessIndex
  have le : Definable₂ W P (· ≤ ·) :=
    fun i j => (lt j i).neg.of_eq (fun _ => not_lt)
  have unary (f : N → N) (i : Nat) (a : ∀ x y, W i x y ↔ y = f x) :
      W i = (fun x y => f x = y) ∧ DefFn W P f := by
    have e : W i = (fun x y => f x = y) :=
      funext fun x => funext fun y => propext ((a x y).trans eq_comm)
    have h := Definable₂.rel W P i
    rw [e] at h
    exact ⟨e,h⟩
  obtain ⟨l,dl⟩ := unary _ _ R.fst_graph
  obtain ⟨r,dr⟩ := unary _ _ R.snd_graph
  let G : PairGraph W fstIndex sndIndex :=
    ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,l,r⟩
  have ind : ∀ {p}, Definable W P p → p 0 → (∀ i, p i → p (R.S i)) → ∀ i, p i := by
    intro b hb a step
    apply ti b hb
    intro i ih
    rcases pred i with rfl | ⟨j,rfl⟩
    · exact a
    · exact step j (ih j ((next j _).mp le_rfl))
  let D : DefArithmetic W P :=
    ⟨R.S, fun j => le_of_not_gt (zero j), next, ind, (unary _ _ R.succ_graph).2,
      le,R.pair,R.left,R.right,G.def_pair,dl,dr,R.left_pair,R.right_pair,
      fun c i => R.lookup (R.pair c i),G.def_app (unary _ _ R.lookup_graph).2,R.append⟩
  have run (c) : Bin D.model (R.run c) := by
    have e : W (runIndex c) = R.run c :=
      funext fun x => funext fun y => propext (R.graph _ _ _)
    rw [← e]
    intro f g a b
    exact D.bin (Definable₂.rel W P (runIndex c)) a b
  exact ⟨inferInstance,inferInstance,⟨R,D.model,rfl,rfl,rfl,order_eq,run,
    fun i => D.bin (Definable₂.rel W P i),rfl,rfl,fun _ _ => rfl⟩,rfl⟩

end RawModel
end OneY.PairPTO.ACA
#print axioms OneY.PairPTO.ACA.RawModel.of_raw
