import OneYTruth.WeakTR.LiftMarkEdge

/-! The origins of the low rows stay left of the suffix on both sides of a positive lift. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

namespace Paired
variable (d : Paired s u a b H)
include d

variable {L M : ℕ}

omit d in
theorem external_hot (h : Hot s c L p) (l : a ≤ c) (e : ExternalBelow s a H y)
    (w : y < last s) (t : j ≤ N) (q : h.ctx.InCone y → H ≤ L) :
    ExternalBelow (expand s N) a H (h.atCol j y) := by
  intro i z r g
  rcases h.read_origin t w g with ⟨x,u,_,rfl⟩|⟨d₀,_,_,eq,_⟩|⟨d₀,n,_,k,_,eq,_⟩
  · have k₀ := e i x r u
    rw [show h.atCol j x = x from (cut h.hit).parentCopy_good j (k₀.trans_le l)]
    exact k₀
  · have := q d₀
    omega
  have := q d₀
  omega

theorem both_external (h : Hot s c L p) (q : Hot u (c+b) M k)
    (l : a ≤ c) (v : a ≤ y) (w : y < last s) (r : j ≤ N)
    (g : marked (expand s N) (expand u N) b (h.atCol j y)) :
    ExternalBelow (expand s N) a H (h.atCol j y) ∧
    ExternalBelow (expand u N) (a+b) (H+1) (h.atCol j y+b) := by
  have e : last s < s.values.length := by unfold last at *;omega
  have t := d.end_eq e
  have z : y+b < last u := by omega
  have m₀ := (d.hot_mark h q l v w r).mp g
  have f (g : h.ctx.InCone y) : H ≤ L ∧ H+1 ≤ M := by
    have v₁ := h.lt
    have k₀ := d.bounds l (v₁.trans e) ((d.region h l (w.trans e) g).mpr m₀)
    rw [h.base,q.base] at k₀
    omega
  rw [← show q.atCol j (y+b) = h.atCol j y+b from d.column_eq h.hit q.hit l j y]
  exact ⟨external_hot h l (d.outside _ v (w.trans e) m₀) w r (fun g => (f g).1),
    external_hot q (Nat.add_le_add_right l b) (d.hidden _ v (w.trans e) m₀) z r
      (fun g => (f ((d.membership h q l (w.trans e)).mp g)).2)⟩

#print axioms both_external
end Paired

end Seed

end OneY.WeakTR
