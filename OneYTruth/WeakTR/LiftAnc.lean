import OneYTruth.WeakTR.LiftEdge

/-! Translated ancestor tests in both directions. The proof does not assume any rule for the missing level. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace LiftTail
variable (d : LiftTail s u a b H)
include d

theorem pull (l : a ≤ x) (v : y < s.values.length) (i : ℕ)
    (t : anc u (levelAt s u b H y i) (x+b) (y+b)) : anc s i x y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have m := t.lt
    have y₀ : a ≤ y := by omega
    generalize e : levelAt s u b H y i = j at t
    cases t with
    | direct g =>
      subst j
      exact .direct ((d.leg l y₀ v i).mp g)
    | @step z _ g q =>
      subst j
      have r := g.lt
      have f : z < y+b := (show anc u (levelAt s u b H y i) z (y+b) from .direct q).lt
      have w : z-b+b = z := by omega
      have z₀ : a ≤ z-b := by omega
      have k := (d.leg z₀ y₀ v i).mp (by rw [w];exact q)
      have p := d.owner z₀ v (show anc s i (z-b) y from .direct k) le_rfl
      exact .step (ih (z-b) (by omega) (by omega) (by rw [p,w];exact g)) k

theorem ancestry (l : a ≤ x) (v : y < s.values.length) (i : ℕ) :
    anc u (levelAt s u b H y i) (x+b) (y+b) ↔ anc s i x y :=
  ⟨d.pull l v i,d.push l v⟩


theorem full_push (l : a ≤ x) (v : y < s.values.length)
    (g : full s x y) : full u (x+b) (y+b) := by
  rw [full,d.height l (g.lt.trans v),d.owner l v g le_rfl]
  exact d.push l v g

#print axioms ancestry
#print axioms full_push
end LiftTail

end Seed

end OneY.WeakTR
