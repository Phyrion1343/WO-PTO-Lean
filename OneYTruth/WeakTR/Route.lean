import OneYTruth.WeakTR.Relocation

/-! Routes compose at any common prefix, with the same map on every captured field. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {v : ZeroY.Expr} {f g : ℕ → ℕ}

theorem carry_fixed (d : Fixes s u n) : Carry s u n id := by
  refine ⟨strictMono_id,fun t => (d.height t).le,fun t => (d.topValue t).symm,
    fun t => (keep_anc d t).symm,fun k t => (keep_anc d t).mp k,fun k t => keep_full d t k,?_,?_,?_,?_⟩
  · intro x y i k a t
    change ht u x+i ≤ ht u y
    rw [← show ht s x = ht u x from d.height (k.lt.trans t),
      ← show ht s y = ht u y from d.height t]
    exact a
  · intro x y z i w k t
    change anc u (ht u z+i) x y
    rw [← show ht s z = ht u z from d.height (w.lt.trans (k.lt.trans t))]
    exact (keep_anc d t).mp k
  · intro x y z w p t
    change Chip u x (ht u y+1) 2 z y
    rw [← show ht s y = ht u y from d.height ((w.above rfl p).lt.trans t)]
    exact w.keep d t
  intro e y w t
  exact ⟨rfl,rfl,rfl,(d.2 _ (w.work.lt.trans (w.later.trans t))).symm.trans w.third⟩

theorem Carry.thenMap (h : Carry s u n f) (k : Carry u v m g)
    (l : ∀ i, i < n → f i < m) : Carry s v n (g ∘ f) := by
  refine ⟨k.mono.comp h.mono,fun t => (h.taller t).trans (k.taller (l _ t)),
    fun t => (k.tip (l _ t)).trans (h.tip t),
    fun t => (k.bottom (l _ t)).trans (h.bottom t),
    fun a t => k.link (h.link a t) (l _ t),
    fun a t => k.allRows (h.allRows a t) (l _ t),
    fun a b t => k.room (h.allRows a t) (h.room a b t) (l _ t),?_,?_,?_⟩
  · intro x y z i w a t
    exact k.toll (h.allRows w (a.lt.trans t)) (h.toll w a t) (l _ t)
  · intro x y z w p t
    exact k.leaf (h.leaf w p t)
      (p.trans_le (h.taller ((w.above rfl p).lt.trans t))) (l _ t)
  intro e y w t
  obtain ⟨eg,ed,ee,_⟩ := h.plate w t
  obtain ⟨bg,bd,be,b₀⟩ := k.plate (h.entry w t) (l _ t)
  rw [ed,eg] at b₀
  exact ⟨bg.trans (congrArg g eg),bd.trans (congrArg g ed),be.trans (congrArg g ee),b₀⟩

theorem Carry.after (h : Carry s u n f) (k : Fixes u v m)
    (l : ∀ i, i < n → f i < m) : Carry s v n f :=
  h.thenMap (carry_fixed k) l

theorem Carry.pre (h : Carry u v n f) (k : Fixes s u n) : Carry s v n f :=
  (carry_fixed k).thenMap h (fun _ a => a)

#print axioms Carry.thenMap

end Seed

end OneY.WeakTR
