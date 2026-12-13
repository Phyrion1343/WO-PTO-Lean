import OneYTruth.ACA.GeoPairNames

/-! A small term language for pure laws of a sparse plan. Applications
are read through graph symbols. Pairing is read through the two projection
graphs. All auxiliary variables are chosen above the free term variables. -/
namespace OneY.PairPTO.ACA.Transfer.PlanLanguage
open Fml PairClause Function

inductive Term
  | v (i : Nat)
  | pair (a b : Term)
  | app (i : Nat) (a : Term)

structure Chart {N : Type} (W : Nat → N → N → Prop) (names : Nat → Nat) where
  G : PairGraph W leftIndex rightIndex
  op : Nat → N → N
  graph : ∀ i, W (names i) = fun a b => op i a = b

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop} {names : Nat → Nat}

namespace Term
def bound : Term → Nat
  | .v x => x+1
  | .pair t u => max t.bound u.bound
  | .app _ t => t.bound

def val (C : Chart W names) (ρ : Nat → N) : Term → N
  | .v i => ρ i
  | .pair t u => C.G.pair (val C ρ t) (val C ρ u)
  | .app i t => C.op i (val C ρ t)

theorem unchanged (C : Chart W names) (ρ : Nat → N) (t : Term) (k : Nat)
    (a : N) (h : t.bound ≤ k) : t.val C (update ρ k a) = t.val C ρ := by
  induction t with
  | v i => exact update_of_ne (Nat.lt_of_succ_le h).ne _ _
  | app i t ih => rw [val, val, ih h]
  | pair t u ih jh =>
    rw [val, val, ih ((le_max_left _ _).trans h), jh ((le_max_right _ _).trans h)]

noncomputable def code (s : Nat → Nat) (t : Term) (k : Nat) : Fml :=
  match t with
  | .v i => .eq i k
  | .pair a b => .ex (k+1) (.and (code s a (k+1))
      (.ex (k+2) (.and (code s b (k+2))
        (.and (.rel leftIndex k (k+1)) (.rel rightIndex k (k+2))))))
  | .app i a => .ex (k+1) (.and (code s a (k+1)) (.rel (s i) (k+1) k))

theorem pure (s : Nat → Nat) (t : Term) (k : Nat) : (t.code s k).Pure := by
  induction t generalizing k <;> simp_all [code,Fml.Pure]

theorem real_code (C : Chart W names) (t : Term) (k : Nat) (h : t.bound ≤ k)
    (ρ : Nat → N) : (t.code names k).Real W P ρ ↔ t.val C ρ = ρ k := by
  induction t generalizing k ρ with
  | v i => rfl
  | app i a ih =>
    have m : a.bound ≤ k+1 := Nat.le_succ_of_le h
    simp only [code, Real, ih _ m, unchanged C ρ a _ _ m, C.graph,
      update_self,update_of_ne (show k ≠ k+1 by omega),val]
    simp
  | pair a b ih jh =>
    have m : a.bound ≤ k+1 := Nat.le_succ_of_le ((le_max_left _ _).trans h)
    have l : b.bound ≤ k+1 := Nat.le_succ_of_le ((le_max_right _ _).trans h)
    have n : b.bound ≤ k+2 := Nat.le_succ_of_le l
    simp only [code, Real, ih _ m, jh _ n, unchanged C _ a _ _ m,
      unchanged C _ b _ _ n, unchanged C ρ b _ _ l, update_self,
      update_of_ne (show k ≠ k+1 by omega), update_of_ne (show k ≠ k+2 by omega),
      update_of_ne (show k+1 ≠ k+2 by omega), ← C.G.graph, val]
    simp

end Term

noncomputable def atom (s : Nat → Nat) (r : Option Nat) (a b : Term) : Fml :=
  let k := max a.bound b.bound
  .ex k (.and (a.code s k) (.ex (k+1) (.and (b.code s (k+1))
    (match r with
     | none => .eq k (k+1)
     | some i => .rel i k (k+1)))))

theorem atom_pure (s : Nat → Nat) (r : Option Nat) (a b : Term) :
    (atom s r a b).Pure := by
  cases r <;> simp [atom, Fml.Pure, Term.pure]

def read (W : Nat → N → N → Prop) : Option Nat → N → N → Prop
  | none => Eq
  | some i => W i

theorem real_atom (C : Chart W names) (r : Option Nat) (a b : Term) (ρ : Nat → N) :
    (atom names r a b).Real W P ρ ↔ read W r (a.val C ρ) (b.val C ρ) := by
  have h : a.bound ≤ max a.bound b.bound := le_max_left _ _
  have l : b.bound ≤ max a.bound b.bound := le_max_right _ _
  have m : b.bound ≤ max a.bound b.bound + 1 := Nat.le_succ_of_le l
  cases r <;>
    simp only [atom, Real, Term.real_code C a _ h, Term.real_code C b _ m,
      Term.unchanged C _ a _ _ h, Term.unchanged C _ b _ _ m,
      Term.unchanged C _ b _ _ l, update_self,
      update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self (max a.bound b.bound))), read] <;> simp

end OneY.PairPTO.ACA.Transfer.PlanLanguage
