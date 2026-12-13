import OneYTruth.PairPTO.KBCode

/-!
# The order type of the sum of run trees

The natural-number presentation is a well-order exactly when every initial
state is accessible. If the ranks are cofinal below an epsilon number, the
order type is that very epsilon number.
-/

namespace OneY.PairPTO.KB
open Ordinal
open scoped Ordinal

private noncomputable def partialSum (δ : Nat → Ordinal.{0}) : Nat → Ordinal.{0}
  | 0 => 0
  | n+1 => partialSum δ n + δ n

private theorem partialSum_mono (δ : Nat → Ordinal.{0}) : Monotone (partialSum δ) :=
  monotone_nat_of_le_succ fun _ => le_self_add

private theorem below_fixed {a b : Ordinal.{0}} (h : ω ^ a = a) (lt : b < a) :
    ω ^ b + 1 < a := by
  have low : ω ^ b < a :=
    lt_of_lt_of_eq ((isNormal_opow one_lt_omega0).strictMono lt) h
  have h₁ : 1 < a := lt_of_lt_of_eq
    (one_lt_opow.mpr ⟨one_lt_omega0, ne_of_gt (lt_of_le_of_lt bot_le lt)⟩) h
  have principal := isPrincipal_add_omega0_opow a
  rw [h] at principal
  exact principal low h₁

private theorem partialSum_lt {δ : Nat → Ordinal.{0}} {a : Ordinal.{0}}
    (h : ω ^ a = a) (hδ : ∀ n, δ n < a) (i : Nat) : partialSum δ i < a := by
  have principal := isPrincipal_add_omega0_opow a
  rw [h] at principal
  induction i with
  | zero => exact lt_of_lt_of_eq (opow_pos a omega0_pos) h
  | succ i ih => exact principal ih (hδ i)

namespace Branching

open Code

variable {X : Type} {R : X → X → Prop} (B : Branching R) (start : Nat → X)

/-- If the sum is well-founded, reflect accessibility even for an arbitrary
order-preserving map of a single run tree into the sum. -/
theorem acc_of_map (wf : WellFounded (B.lt start)) {x : X} (i : Nat)
    (f : B.Node x → Nat) (hi : f (B.root x) = i)
    (h : ∀ p q, B.before x p q → B.lt start (f p) (f q)) : Acc R x := by
  induction i using wf.induction generalizing x with
  | h i ih =>
    constructor
    intro y hy
    obtain ⟨j, hj, rfl⟩ := B.steps.mp hy
    have rootlt := h _ _ (B.push_lt_root hj (B.root _))
    rw [hi] at rootlt
    exact ih _ rootlt (fun p => f (B.push hj p)) rfl
      (fun p q hpq => h _ _ (B.push_lt_push hj hpq))

theorem accessible (wf : WellFounded (B.lt start)) (n : Nat) : Acc R (start n) :=
  B.acc_of_map start wf _ (B.write start n) rfl
    (fun p q h => (B.lt_write start n p q).mpr h)

variable (a : ∀ n, Acc R (start n))

include a

private noncomputable def width (n : Nat) : Ordinal.{0} :=
  letI := B.order (a n)
  type (B.before (start n))

private noncomputable def inBlock (p : Data) (hp : B.legal start p) : Ordinal.{0} :=
  letI := B.order (a p.1)
  typein (B.before (start p.1)) ⟨p.2, hp⟩

private noncomputable def value (i : Nat) : Ordinal.{0} :=
  partialSum (B.width start a) (B.read start i).1 +
    B.inBlock start a (B.read start i) (B.legal_read start i)

private theorem end_lt (i : Nat) :
    B.value start a i < partialSum (B.width start a) ((B.read start i).1 + 1) := by
  letI := B.order (a (B.read start i).1)
  unfold value
  rw [partialSum]
  exact add_lt_add_right (typein_lt_type _ _) _

private theorem within {p q : Data} (hp : B.legal start p) (hq : B.legal start q)
    (e : p.1 = q.1) (l : Before p.2 q.2) :
    B.inBlock start a p hp < B.inBlock start a q hq := by
  rcases p with ⟨n,p⟩
  rcases q with ⟨m,q⟩
  change n = m at e
  subst m
  letI := B.order (a n)
  exact (typein_lt_typein (B.before (start n))).mpr l

private theorem value_lt {i j : Nat} (h : B.lt start i j) :
    B.value start a i < B.value start a j := by
  rcases h with l | ⟨e, l⟩
  · exact lt_of_lt_of_le (B.end_lt start a i)
      ((partialSum_mono _ (Nat.succ_le_iff.mpr l)).trans le_self_add)
  · unfold value
    have cmp := B.within start a (B.legal_read start i) (B.legal_read start j) e l
    rw [e]
    exact add_lt_add_right cmp _

theorem orderSum : IsWellOrder Nat (B.lt start) where
  wf := Subrelation.wf (fun h => B.value_lt start a h)
    (InvImage.wf (B.value start a) wellFounded_lt)
  trichotomous i j hij hji := by
    apply B.read_injective start
    have e : (B.read start i).1 = (B.read start j).1 :=
      Nat.le_antisymm (Nat.le_of_not_gt (fun l => hji (.inl l)))
        (Nat.le_of_not_gt (fun l => hij (.inl l)))
    apply Prod.ext e
    rcases Before.trichotomy (B.read start i).2 (B.read start j).2 with l | l | l
    · exact (hij (.inr ⟨e, l⟩)).elim
    · exact l
    · exact (hji (.inr ⟨e.symm, l⟩)).elim

end Branching

namespace Branching

variable {X : Type} {R : X → X → Prop} (B : Branching R) (start : Nat → X)

theorem wf_sum_iff : WellFounded (B.lt start) ↔ ∀ n, Acc R (start n) :=
  ⟨B.accessible start, fun a => (B.orderSum start a).wf⟩

variable (a : ∀ n, Acc R (start n))

theorem rank_lt_sum (n : Nat) :
    letI := B.orderSum start a
    (a n).rank < type (B.lt start) := by
  letI := B.orderSum start a
  have h := B.rank_le_code (a n) (fun p => typein (B.lt start) (B.write start n p))
    (fun p q h => (typein_lt_typein (B.lt start)).mpr ((B.lt_write start n _ _).mpr h))
  exact lt_of_le_of_lt h (typein_lt_type _ _)

private theorem typein_le_value (i : Nat) :
    letI := B.orderSum start a
    typein (B.lt start) i ≤ B.value start a i := by
  letI := B.orderSum start a
  induction i using (B.orderSum start a).wf.induction with
  | h i ih =>
    apply le_of_forall_lt
    intro o ho
    obtain ⟨j, rfl⟩ := typein_surj (B.lt start) (ho.trans (typein_lt_type _ i))
    have l := (typein_lt_typein (B.lt start)).mp ho
    exact lt_of_le_of_lt (ih j l) (B.value_lt start a l)

theorem type_sum_le {α : Ordinal.{0}} (hε : ω ^ α = α)
    (h' : ∀ n, (a n).rank < α) :
    letI := B.orderSum start a
    type (B.lt start) ≤ α := by
  letI := B.orderSum start a
  have hw (n : Nat) : B.width start a n < α :=
    lt_of_le_of_lt (B.type_le (a n)) (below_fixed hε (h' n))
  apply le_of_forall_lt
  intro o ho
  obtain ⟨i, rfl⟩ := typein_surj (B.lt start) ho
  exact lt_of_le_of_lt (B.typein_le_value start a i)
    ((B.end_lt start a i).trans (partialSum_lt hε hw _))

/-- Exact evaluation of the sum on all natural codes. -/
theorem type_sum_eq {α : Ordinal.{0}} (hε : ω ^ α = α)
    (h : IsLUB (Set.range fun n => (a n).rank) α)
    (h' : ∀ n, (a n).rank < α) :
    letI := B.orderSum start a
    type (B.lt start) = α := by
  letI := B.orderSum start a
  refine le_antisymm (B.type_sum_le start a hε h') (h.2 ?_)
  rintro _ ⟨n, rfl⟩
  exact (B.rank_lt_sum start a n).le

end Branching

#print axioms Branching.wf_sum_iff
#print axioms Branching.type_sum_eq

end OneY.PairPTO.KB
