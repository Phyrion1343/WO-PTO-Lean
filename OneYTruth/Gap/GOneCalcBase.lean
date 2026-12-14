import OneYTruth.OmegaPTO.FormulaRaw
import OneYTruth.ACA.GeoPairPull

/-! The internal band bound in the pair table. Its final layer is r. -/
namespace OmegaY.PTO.Gap.GOneCalc
open OneY.PairPTO.ACA
variable {N : Type} {W : ℕ → N → N → Prop}

def language (W : ℕ → N → N → Prop) (r : N) (L E : N → Prop) :=
  PairClause.voc (Sentence.decode W L) (Sentence.decode W E) (W lessIndex)
    (W Raw.fstIndex) (W Raw.sndIndex) (W Raw.lookupIndex) (fun x _ => ¬ W lessIndex r x)

def reading (A : Raw W) (r : N) (L E : N → Prop) : PairClause.Reading (language W r L E) where
  G := ⟨A.pair,A.left,A.right,A.left_pair,A.right_pair,A.pair_unpair,
    funext fun x => funext fun y => propext ((A.fst_graph x y).trans eq_comm),
    funext fun x => funext fun y => propext ((A.snd_graph x y).trans eq_comm)⟩
  lookup := A.lookup
  get := (Sentence.data A 0 0 L E).get

structure Laws {V : ℕ → N → N → Prop} (Q : PairClause.Reading V) : Prop where
  trans : ∀ x y z, V 0 x y → V 0 y z → V 0 x z
  seed : ∃ x y, V 0 x y ∧ ∀ k, V 6 k k → Q.R k x x y
  weaken : ∀ k p q x y, V 0 p q → Q.R k q x y → Q.R k p x y
  reflect : Q.ImpliesReflect

def Witness (A : Raw W) (D : (N → Prop) → Prop) (r : N) :=
  ∃ L, D L ∧ ∃ E, D E ∧ Laws (reading A r L E) ∧ Induct D (Sentence.decode W L)

end OmegaY.PTO.Gap.GOneCalc
