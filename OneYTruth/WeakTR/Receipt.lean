import OneYTruth.WeakTR.Reserve

/-! A sealed program has no right to use its internal endpoint until that endpoint is active. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

/-- Test the callback in *every* transported activation of its address.
The renaming is part of the callback, so the public data and private
data can be required to travel along the same map. -/
abbrev Test := (ℕ → ℕ) → World → Prop

def Test.rebase (K : Test) (f : ℕ → ℕ) : Test := fun g => K (g ∘ f)

def Filed (w : World) (a : ℕ) (K : Test) :=
  ∀ v f, Future w a v f → K f v

variable {K J : Test}

theorem Filed.move (h : Filed w a K) (m : Image w a v f) : Filed v (f a) (K.rebase f) :=
  fun _ _ l => h _ _ (m.later l)

theorem Filed.weaken (h : Filed w a K) (d : ∀ v f, Future w a v f → K f v → J f v) :
    Filed w a J := fun _ _ m => d _ _ m (h _ _ m)

structure Receipt (w : World) (k b a x y z : ℕ) (K : Test) : Prop where
  ready : Lower w.word k a x y z b
  record : Filed w z K

namespace Receipt
variable (h : Receipt w k b a x y z K)
include h

theorem before : z < b := h.ready.1.sleep.early

theorem move (m : Image w b v f) :
    Receipt v k (f b) (f a) (f x) (f y) (f z) (K.rebase f) :=
  ⟨m.map.lower h.ready (Nat.lt_succ_self _),h.record.move (m.short h.before.le)⟩

/-- Possession of an unopened receipt does not supply the full
edge at the return point. This is an additional, independent premise. -/
theorem collect (r : full w.word b c) (l : c < w.stop) :
    ∃ v : World, StrictDescent v.word w.word ∧ v.known = w.known ∧
      Future w c v id ∧ Receipt v k v.stop a x y z K := by
  obtain ⟨u,j,n,f,d⟩ := bounce h.ready r l
  let v : World := ⟨u,w.known⟩
  have m : Future w c v id :=
    ⟨⟨(History.descent_lt j).le,Set.Subset.rfl,carry_fixed f⟩,History.descent_lt j,n.symm⟩
  exact ⟨v,j,rfl,m,d,h.record.move (m.toImage.short (h.before.trans r.lt).le)⟩

theorem revive (l : anc w.word 0 b w.stop) :
    ∃ (v : World) (f : ℕ → ℕ), Woken w.word v.word a x y z b f ∧
      v.known = w.known ∧ Image w b v id ∧ Future w z v f ∧ K f v := by
  obtain ⟨u,f,r⟩ := wake h.ready.1 l
  let v : World := ⟨u,w.known⟩
  have j := History.descent_lt r.step
  have m : Future w z v f := ⟨⟨j.le,Set.Subset.rfl,r.new⟩,j,r.endAt.symm⟩
  exact ⟨v,f,r,rfl,Image.fixed j.le Set.Subset.rfl r.early l.lt,m,h.record _ _ m⟩
end Receipt

theorem issueReceipt (h : Duo w.word a x y) (r : anc w.word 0 y z)
    (l : z < b) (m : b < w.stop) (g : anc w.word 0 y w.stop)
    (k : ℕ) (d : Filed w z K) :
    ∃ (v : World) (f : ℕ → ℕ), Issued w.word v.word k a x y z b f ∧ v.known = w.known ∧
      Future w b v f ∧ Receipt v k (f a) a x y z K := by
  obtain ⟨u,f,i⟩ := issue h r l m g k
  let v : World := ⟨u,w.known⟩
  have j := History.descent_lt i.descent
  have e : Image w z v id := Image.fixed j.le Set.Subset.rfl i.early (l.trans m)
  exact ⟨v,f,i,rfl,⟨⟨j.le,Set.Subset.rfl,i.late⟩,j,i.terminal.symm⟩,i.output,d.move e⟩

#print axioms Receipt.collect
#print axioms Receipt.revive
#print axioms issueReceipt

end Run

end OneY.WeakTR
