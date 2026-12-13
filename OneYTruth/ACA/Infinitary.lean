import OneYTruth.PairPTO.Epsilon
import Mathlib.SetTheory.Ordinal.Principal

/-! Infinitary propositional sequents with one open predicate.
The extra progress rule is the hypothesis of the target transfinite induction.
Arithmetic truth values are represented by empty conjunctions and disjunctions. -/
namespace OneY.PairPTO.ACA
open Ordinal
open scoped Ordinal

inductive Form : Type
  | lit (sign : Bool) (x : Nat)
  | node (all : Bool) (dom : Nat → Prop) (f : Nat → Form)

def Form.neg : Form → Form
  | .lit b n => .lit (!b) n
  | .node b d f => .node (!b) d (fun i => (f i).neg)

@[simp] theorem Form.neg_neg (A : Form) : A.neg.neg = A := by
  induction A with
  | lit b n => simp [neg]
  | node b d f ih => simp [neg, ih]

inductive Small : Nat → Form → Prop where
  | lit {k b n} : Small (k+1) (.lit b n)
  | node {k b} {d : Nat → Prop} {f : Nat → Form} (sub : ∀ i, d i → Small k (f i)) :
      Small (k+1) (.node b d f)

inductive Der (R : Nat → Nat → Prop) (k : Nat) : Ordinal.{0} → Set Form → Prop where
  | ax {h Γ n} (pos : Form.lit true n ∈ Γ) (neg : Form.lit false n ∈ Γ) : Der R k h Γ
  | prog {h Γ n} (pos : Form.lit true n ∈ Γ)
      {a : Nat → Ordinal.{0}} (lt : ∀ i, R i n → a i < h)
      (sub : ∀ i, R i n → Der R k (a i) (insert (.lit true i) Γ)) : Der R k h Γ
  | conj {h Γ d f} (mem : Form.node true d f ∈ Γ)
      {a : Nat → Ordinal.{0}} (lt : ∀ i, d i → a i < h)
      (sub : ∀ i, d i → Der R k (a i) (insert (f i) Γ)) : Der R k h Γ
  | disj {h Γ d f i a} (mem : Form.node false d f ∈ Γ) (hi : d i)
      (lt : a < h) (sub : Der R k a (insert (f i) Γ)) : Der R k h Γ
  | cut {h Γ A a b} (sm : Small k A)
      (la : a < h) (lb : b < h)
      (l : Der R k a (insert A Γ)) (r : Der R k b (insert A.neg Γ)) : Der R k h Γ

end OneY.PairPTO.ACA
