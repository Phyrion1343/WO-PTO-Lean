import OneYTruth.ACA.GeoPairClause

/-! Semantics of the reflection-pair clauses over any number domain.
Only unpairing and sequence lookup must be functional. -/
namespace OneY.PairPTO.ACA.PairClause
open Fml Transfer

structure Reading {N : Type} (V : Nat → N → N → Prop) where
  G : PairGraph V 3 4
  lookup : N → N
  get : V 5 = fun x y => lookup x = y

namespace Reading
variable {N : Type} {V : Nat → N → N → Prop} {P : N → Prop}
variable (D : Reading V)

def R (k p x y : N) : Prop := V 1 (D.G.pair k p) (D.G.pair x y)
def val (f i : N) : N := D.lookup (D.G.pair f i)

def Inc (n f : N) : Prop :=
  ∀ i j, V 2 i j → V 2 j n → V 0 (D.val f i) (D.val f j)

def Low (n f b : N) : Prop := ∀ i, V 2 i n → V 0 (D.val f i) b

def Keep (n f g : N) : Prop :=
  ∀ k i x y, ¬ V 2 x i → V 2 x y → V 2 y n →
    D.R k (D.val f i) (D.val f x) (D.val f y) →
    D.R k (D.val g i) (D.val g x) (D.val g y)

def End (n c K θ β f z g : N) : Prop :=
  ∀ k i x, ¬ V 2 x i → V 2 x n →
    (V 2 k K ∨ (k = K ∧ V 2 i c ∧ V 0 (D.val f i) θ)) →
    D.R k (D.val f i) (D.val f x) β →
    D.R k (D.val g i) (D.val g x) z

def ImpliesReflect : Prop :=
  ∀ n c K θ β f z, V 2 c n → D.val f c = z → D.Inc n f → D.Low n f β → D.R K θ z β →
    ∃ g, D.Inc n g ∧ (∀ i, V 2 i c → D.val g i = D.val f i) ∧ D.Low n g z ∧
      D.Keep n f g ∧ D.End n c K θ β f z g

structure Laws : Prop where
  irrefl : ∀ x, ¬ V 0 x x
  trans : ∀ x y z, V 0 x y → V 0 y z → V 0 x z
  total : ∀ x y, V 0 x y ∨ x = y ∨ V 0 y x
  seed : ∃ x y, V 0 x y ∧ ∀ k, V 6 k k → D.R k x x y
  shape : ∀ k p x y, D.R k p x y → V 6 k k ∧ (p = x ∨ V 0 p x) ∧ V 0 x y
  weaken : ∀ k p q x y, V 0 p q → D.R k q x y → D.R k p x y
  reflect : D.ImpliesReflect

theorem real_paired (x y z) (ρ : Nat → N) :
    (paired x y z).Real V P ρ ↔ D.G.pair (ρ x) (ρ y) = ρ z := (D.G.graph _ _ _).symm

theorem real_edge (k p x y : Nat) (hk : k < 20) (hp : p < 20) (hx : x < 20) (hy : y < 20)
    (ρ : Nat → N) : (edge k p x y).Real V P ρ ↔ D.R (ρ k) (ρ p) (ρ x) (ρ y) := by
  simp only [edge,Real,D.real_paired]
  simp [R,hk.ne,hp.ne,hx.ne,hy.ne,show k ≠ 21 by omega,show p ≠ 21 by omega,
    show x ≠ 21 by omega,show y ≠ 21 by omega]

theorem real_slot (f i x : Nat) (hf : f < 20) (hi : i < 20) (hx : x < 20)
    (ρ : Nat → N) : (slot f i x).Real V P ρ ↔ D.val (ρ f) (ρ i) = ρ x := by
  simp only [slot,Real,D.real_paired,D.get]
  simp [val,hf.ne,hi.ne,hx.ne]

theorem real_ordered (f : Nat) (hf : f < 8) (ρ : Nat → N) :
    (ordered f).Real V P ρ ↔ D.Inc (ρ 0) (ρ f) := by
  simp only [ordered,real_all,real_arr,Real,D.real_slot f 8 10 (by omega) (by decide) (by decide),
    D.real_slot f 9 11 (by omega) (by decide) (by decide)]
  simp [Inc,hf.ne,show f ≠ 9 by omega,show f ≠ 10 by omega,show f ≠ 11 by omega]

theorem real_below (f z : Nat) (hf : f < 8) (hz : z < 8) (ρ : Nat → N) :
    (below f z).Real V P ρ ↔ D.Low (ρ 0) (ρ f) (ρ z) := by
  simp only [below,real_all,real_arr,Real,D.real_slot f 8 9 (by omega) (by decide) (by decide)]
  simp [Low,hf.ne,hz.ne,show f ≠ 9 by omega,show z ≠ 9 by omega]

theorem real_fixed (ρ : Nat → N) :
    fixed.Real V P ρ ↔ ∀ i, V 2 i (ρ 1) → D.val (ρ 7) i = D.val (ρ 5) i := by
  simp (disch := decide) only [fixed,real_all,real_arr,Real,D.real_slot]
  simp

set_option maxHeartbeats 1500000 in
theorem real_inside (ρ : Nat → N) :
    inside.Real V P ρ ↔ D.Keep (ρ 0) (ρ 5) (ρ 7) := by
  simp (disch := decide) only [inside,real_all,real_arr,Real,D.real_slot,D.real_edge]
  simp [Keep]

set_option maxHeartbeats 1000000 in
theorem real_top (ρ : Nat → N) :
    top.Real V P ρ ↔ D.End (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) := by
  simp (disch := decide) only [top,real_all,real_arr,real_alt,Real,D.real_slot,D.real_edge]
  simp [End]

set_option maxHeartbeats 800000 in
theorem real_reflect (ρ : Nat → N) : reflect.Real V P ρ ↔ D.ImpliesReflect := by
  simp (disch := decide) only [reflect,real_all,real_arr,Real,D.real_slot,D.real_edge,
    D.real_inside,D.real_top,D.real_fixed,D.real_ordered,D.real_below]
  simp [ImpliesReflect]

theorem real_body (ρ : Nat → N) : body.Real V P ρ ↔ D.Laws := by
  simp (disch := decide) only [body,linear,seed,shape,weaken,real_all,real_alt,
    real_arr,Real,D.real_edge,D.real_reflect]
  simp
  constructor
  · rintro ⟨⟨a,b,c⟩,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩
  · exact fun h => ⟨⟨h.irrefl,h.trans,h.total⟩,h.seed,h.shape,h.weaken,h.reflect⟩

end Reading
end OneY.PairPTO.ACA.PairClause
