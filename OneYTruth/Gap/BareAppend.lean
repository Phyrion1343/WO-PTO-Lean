import OneYTruth.Gap.BarePair
import OneYTruth.Gap.KitEval

/-!
# Appending a symbol to a numerical tuple

The program for lookup iterates the right projection, then takes
the left projection. Two internal inductions prove the identity for
a prepended symbol and the append law at every number of the model.
They are obtained below from the pure definitions of the two program
graphs, without assuming that numerical tuples are externally finite.
-/
namespace OmegaY.PTO.Gap.BareAppend
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Nat.Partrec (Code)
open KitEval
variable {X : Type} {K : Kit X} {L : X → X → Prop}

def skip : Code := .prec .id (.comp .right (.comp .right .right))

theorem primitive : NoSearch skip := by
  simp only [skip,Code.id,NoSearch,true_and]

variable (q : Equations K) (d : Discrete K L)
    (lk : ∀ x y, K.run Raw.lookupCode x y ↔ y = K.lookup x)

noncomputable def rest (x i : X) := (q.total skip primitive (K.pair x i)).choose

theorem rest_spec (x i : X) : K.run skip (K.pair x i) (rest q x i) :=
  (q.total skip primitive _).choose_spec

theorem rest_zero (x : X) : rest q x K.zero = x :=
  q.functional _ _ _ _ (rest_spec q x _) ((q.prec_zero _ _ _ _).mpr (q.identity x))

theorem rest_step (x i : X) : rest q x (K.S i) = K.right (rest q x i) := by
  apply q.functional _ _ _ _ (rest_spec q x _)
  rw [skip,q.prec_succ]
  refine ⟨_,rest_spec q x i,(q.comp_eq _ _ _ _).mpr ⟨_,?_,(q.right_eq _ _).mpr rfl⟩⟩
  exact (q.comp (q.right x (K.pair i (rest q x i)))).mpr (q.right _ _)

def digit (K : Kit X) (c n : X) := K.lookup (K.pair c n)

include lk in
theorem read (x i : X) : digit K x i = K.left (rest q x i) := by
  apply Eq.symm
  apply (lk _ _).mp
  exact (q.comp (rest_spec q x i)).mpr ((q.left_eq _ _).mpr rfl)

def AppendAt (K : Kit X) (L : X → X → Prop) (n : X) : Prop :=
  ∀ c x, ∃ t, digit K t n = x ∧ ∀ j, L j n → digit K t j = digit K c j

structure Induction (q : Equations K) (L : X → X → Prop) : Prop where
  shift : ∀ x c, Induced K (fun i => rest q (K.pair x c) (K.S i) = rest q c i)
  write : Induced K (AppendAt K L)

variable (ins : Induction q L)
include ins

theorem shift (x c i : X) : rest q (K.pair x c) (K.S i) = rest q c i := by
  apply ins.shift x c _ _ i
  · rw [rest_step,rest_zero,rest_zero,q.right_pair]
  · intro j prev
    rw [rest_step,prev,rest_step]

include lk in
theorem read_step (x c i : X) : digit K (K.pair x c) (K.S i) = digit K c i := by
  rw [read q lk,read q lk,shift q ins]

omit ins in
include lk q in
theorem read_zero (x c : X) : digit K (K.pair x c) K.zero = x := by
  rw [read q lk,rest_zero,q.left_pair]

include d lk in
theorem append (c n x : X) :
    ∃ t, K.lookup (K.pair t n) = x ∧
      ∀ i, L i n → K.lookup (K.pair t i) = K.lookup (K.pair c i) := by
  apply ins.write _ _ n c x
  · intro _ y
    exact ⟨K.pair y K.zero,read_zero q lk _ _,fun i h => (d.zero i h).elim⟩
  · intro j prior a y
    obtain ⟨b,t,rfl⟩ : ∃ b t, K.pair b t = a := ⟨_,_,q.pair_unpair _⟩
    obtain ⟨v,r,w⟩ := prior t y
    refine ⟨K.pair b v,(read_step q lk ins _ _ _).trans r,fun i h => ?_⟩
    rcases d.pred i with rfl|⟨u,rfl⟩
    · rw [read_zero q lk,read_zero q lk]
    rw [read_step q lk ins,read_step q lk ins]
    exact w _ ((d.shift _ _).mp h)

omit ins

section Head
open Thin Reduct Formula Function
variable {U : Type} {V : ℕ → U → U → Prop}
    (H : HeadData V) (N : BareNumbers.Naturals H)
    (K : Kit (Num V)) (q : Equations K)
    (z : K.zero = N.zero) (s : K.S = N.S)
    (tail : PairGraph.Defines H (rest q))
    (D : PairGraph.Defines H (digit K))

def allNum (i w : ℕ) (p : Formula) := (bounded i w p.neg).neg

theorem all_small {p : Formula} {i w : ℕ} (l : i ≠ w) (m : Matrix false p) :
    Matrix false (allNum i w p) := .neg (.bd i w l (.neg m))

theorem all_real (p : Formula) (i w : ℕ) (l : i ≠ w) (σ : ℕ → Old V) (e : (σ w).val = H.omega) :
    (allNum i w p).Real (part V) (fun _ => True) σ (fun _ _ => False) ↔
    ∀ x : Num V, p.Real (part V) (fun _ => True) (update σ i (PairGraph.oldNum H x))
      (fun _ _ => False) := by
  rw [allNum,Real,PairGraph.bounded_num H _ _ _ l _ e]
  simp only [Real,not_exists,not_not]

def keep := allNum 5 1 (.imp (bel 5 0) (bounded 6 1
  (.and (D.form 1 4 5 6) (D.form 1 2 5 6))))

def canAppend := allNum 2 1 (allNum 3 1 (bounded 4 1
    (.and (D.form 1 4 0 3) (keep H K D))))

theorem canAppend_small : Matrix false (canAppend H K D) :=
  all_small (by decide) (all_small (by decide) (.bd _ _ (by decide)
    (.both (D.small _ _ _ _) (all_small (by decide) (Val.imp_matrix (.mem _ _)
      (.bd _ _ (by decide) (.both (D.small _ _ _ _) (D.small _ _ _ _))))))))

def init (n : Num V) := update (fun _ : ℕ => NatPlus.wObj H) 0 (OldInduction.old H n)

theorem canAppend_real (n : Num V) :
    (canAppend H K D).Real (part V) (fun _ => True) (init H n) (fun _ _ => False) ↔
    AppendAt K (fun x y => Mem V x.val y.val) n := by
  unfold canAppend AppendAt
  rw [all_real H _ _ _ (by decide) _ (by simp [init,NatPlus.wObj])]
  refine forall_congr' fun c => ?_
  rw [all_real H _ _ _ (by decide) _ (by simp [init,NatPlus.wObj])]
  refine forall_congr' fun x => ?_
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [init,NatPlus.wObj])]
  refine exists_congr fun b => ?_
  rw [Real]
  refine and_congr (D.spec _ _ _ _ _ b n x ?_ ?_ ?_ ?_) ?_
  all_goals try (solve | simp [init,NatPlus.wObj,PairGraph.oldNum,OldInduction.old])
  unfold keep
  rw [all_real H _ _ _ (by decide) _ (by simp [init,NatPlus.wObj])]
  refine forall_congr' fun j => ?_
  rw [real_imp]
  refine imp_congr ?_ ?_
  · simp (disch := decide) only [bel,Real,init,update_of_ne,update_self]; rfl
  rw [PairGraph.bounded_num H _ _ _ (by decide) _ (by simp [init,NatPlus.wObj])]
  have eq : (∃ i, digit K b j = i ∧ digit K c j = i) ↔ digit K b j = digit K c j := by
    simp only [exists_eq_left']; exact eq_comm
  refine Iff.trans ?_ eq
  refine exists_congr fun y => ?_
  rw [Real]
  refine and_congr (D.spec _ _ _ _ _ b j y ?_ ?_ ?_ ?_) (D.spec _ _ _ _ _ c j y ?_ ?_ ?_ ?_) <;>
    simp [init,NatPlus.wObj,PairGraph.oldNum,OldInduction.old]

include z s tail D in
theorem induction : Induction q (fun x y => Mem V x.val y.val) := by
  constructor
  · intro x c
    unfold Induced
    rw [z,s]
    exact BarePair.by_eq N
      (BarePair.Term.binary tail (BarePair.fst H (K.pair x c) c) ((BarePair.arg H _ _).succ N))
      (BarePair.Term.binary tail (BarePair.snd H _ _) (BarePair.arg H _ _))
  · unfold Induced
    rw [z,s]
    exact BareNumbers.induction H N _ (canAppend_small H K D)
      (fun _ => NatPlus.wObj H) _ (canAppend_real H K D)

end Head

#print axioms rest_step
#print axioms append
#print axioms induction

end OmegaY.PTO.Gap.BareAppend
