import OneYTruth.WeakTR.Callback

/-! Opening a sleeping archive on a true edge, with a return to the same high user. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

variable {L M X Y : RealName} {m : ℕ}

variable {E : Diagram} {R U : Vault}

theorem Gate.wakeAt (h : Gate P k E i w a b) (p : anc w.word 0 b w.stop)
    (l : (E.link j i).Has w) (m : Return P k E j w a b) : Win P w := by
  obtain ⟨e,u,x,y,z,t,d⟩ := h
  obtain ⟨s,f,r⟩ := wake t p
  let v : World := ⟨s,w.known⟩
  have o : v.known = w.known := rfl
  have g : v.rank < w.rank := History.descent_lt r.step
  have a₀ : Future w z v f := ⟨⟨g.le,Set.Subset.rfl,r.new⟩,g,r.endAt.symm⟩
  have y₀ := d _ _ a₀
  have c : E.map f = E := (e.fixed (g:=id)
    (fun _ h => r.same _ (h.trans t.start))).trans E.ident
  unfold archive at y₀
  rw [c,r.same _ t.start] at y₀
  have z₀ : b < v.stop :=
    (r.after.trans (r.new.mono (t.order.trans t.sleep.internal.lt))).trans_eq r.endAt.symm
  have u₀ := Image.fixed g.le (show w.known ⊆ v.known from Set.Subset.rfl) r.early p.lt
  have l₀ := e.link_move l r.early g.le (show w.known ⊆ v.known from Set.Subset.rfl)
    (t.reach.lt.trans p.lt).le (t.reach.lt.trans z₀).le
  apply Win.back _ r.step o
  exact (m.back u₀).awake e r.old.reach z₀ y₀.1 y₀.2 l₀

theorem Gate.request (h : Gate P k E i w a w.stop) (l : (E.link j i).Has w)
    (d : Reserve w p (n+1) w.stop) (m : ht w.word a < p.cost w.word)
    (body : ∀ v f, Pass w p v f → Reserve v (p.map f) n v.stop →
      ∀ c, Child P k (E.map f) j v c (f a) v.stop → Win P v) : Win P w := by
  obtain ⟨v,b,z,o⟩ := d.space Set.Subset.rfl
  have u : 2 < p.cost w.word :=
    (show 2 ≤ 13 by decide).trans_lt (h.2.1.trans m)
  apply Win.back _ z.step o
  apply (h.cross z.first m).wakeAt (z.path 0 (Nat.zero_lt_of_lt m)) (j:=j)
  · exact l.cross z.second u
  intro t g e
  exact body t g ⟨v,b,z.first,e⟩ (z.left.run e)

#print axioms Gate.request

end

end Value

end Run

end OneY.WeakTR
