import OneYTruth.WeakTR.ShorterList

/-! Agreeing suffixes with a common translation. All external references are hidden, but their genuine heights and tops remain visible. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

structure SameTail (s u : ZeroY.Expr) (a b : ℕ) : Prop where
  base : a ≤ s.values.length
  size : u.values.length = s.values.length+b
  sign : ∀ x, a ≤ x → x < s.values.length →
    signatureAt u (a+b) (x+b) = signatureAt s a x

theorem Cold.tail (h : Hit s 0 k c) (N : ℕ) :
    SameTail (expand s N) (expand s (N+1)) c (last s-c) := by
  refine ⟨?_,short_width h N,?_⟩
  · have t := cut_left h
    rw [h.width]
    unfold last at *
    omega
  intro x v w
  rw [Nat.add_sub_of_le (cut_left h).le]
  exact short_sign h v w

theorem SameTail.height (p : SameTail s u a b) (l : a ≤ x) (v : x < s.values.length) :
    ht u (x+b) = ht s x := congrArg Prod.fst (p.sign x l v)

theorem SameTail.tip (p : SameTail s u a b) (l : a ≤ x) (v : x < s.values.length) :
    top u (x+b) = top s x := congrArg (fun s => s.2.1) (p.sign x l v)

theorem SameTail.parent (p : SameTail s u a b) (l : a ≤ x) (v : x < s.values.length)
    (k : a ≤ y) (i : ℕ) :
    par u i (x+b) = some (y+b) ↔ par s i x = some y := by
  have e : localRef (a+b) (par u i (x+b)) = localRef a (par s i x) :=
    congrArg (fun t => t.2.2 i) (p.sign x l v)
  have eq (t z : ℕ) (l : t ≤ z) (o : Option ℕ) :
      localRef t o = some (z-t) ↔ o = some z := by
    cases o with
    | none => simp [localRef]
    | some x =>
      by_cases e : x < t
      · simp [localRef,e, (e.trans_le l).ne]
      simp only [localRef,if_neg e,Option.some.injEq]
      exact ⟨fun r => by omega, fun r => by rw [r]⟩
  rw [← eq (a+b) (y+b) (by omega),← eq a y k,e,Nat.add_sub_add_right]

#print axioms SameTail.parent

end Seed

end OneY.WeakTR
