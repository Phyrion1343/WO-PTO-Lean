import OneYTruth.WeakTR.Basics

/-! Ordinary separators before the unused declaration sites. The early argument and the relocated archive travel by different maps. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

open Source.Book
variable {ρ : Env} {Γ H : Sheet} {S : Kind}

variable {m : ℕ}

theorem full_last (h : full w.word b a) (r : full w.word a w.stop) :
    full w.word b w.stop := extend h r

theorem early_landing (e : Split w.word v.word b (ht w.word b) y f) (t : top w.word b = 1)
    (n : w.known ⊆ v.known) (r : full w.word b y) :
    Landing w (ht w.word b) v v.stop := by
  have m := atSplit (v:=v) e t n
  have g : anc v.word (ht w.word b) (f b) v.stop := by
    rw [show v.stop = f y from e.terminal]
    exact e.new.link r (Nat.lt_succ_self _)
  refine ⟨m.step,n,m.same,m.later.trans g.lt.le,⟨b,t,e.pay,?_⟩,?_⟩
  · exact fun i h => (e.cross _ _ (down e.pay h.le) h).trans (down g h.le)
  exact fun x h => (m.into x h).trans (down g h.le)

structure Stopper (w : World) (a b : ℕ) : Prop where
  earlier : full w.word b a
  tip : top w.word b = 1
  available : full w.word a w.stop

namespace Stopper
variable (d : Stopper w a b)
include d

theorem access : full w.word b w.stop := extend d.earlier d.available

theorem move (m : Shift w a D v f) : Stopper v (f a) (f b) := by
  have h := m.image d.available.lt
  have l : ht w.word a < (Charge a D).cost w.word := by rw [Charge,offset_cost]; omega
  refine ⟨h.map.allRows d.earlier (Nat.lt_succ_self _),
    (h.map.tip (Nat.lt_succ_of_le d.earlier.lt.le)).trans d.tip,?_⟩
  rcases m with ⟨u,x,t,r⟩|⟨rfl,t⟩
  · rw [← r.endAt]
    exact r.map.allRows (t.fullEdge d.available l) (Nat.lt_succ_self _)
  exact t.fullEdge d.available l

theorem travel (m : Travel w a D v f) : Stopper v (f a) (f b) := by
  induction m generalizing b with
  | one h => exact d.move h
  | comp _ _ i j => exact j (i d)

theorem receive (c : Fuel a D (n+1) w) (g : A.Has w)
    (l : A.fee.cost w.word < ht w.word b) (p : A.fee.At w.word w.stop)
    (rest : ∀ v f, Shift w a D v f → Fuel (f a) D n v →
      Prior b f id → w.stop ≤ f b → A.Has v → Win P v) : Win P w := by
  obtain ⟨u,y,t,r⟩ := Reserve.space c Set.Subset.rfl
  apply Win.back _ t.step r
  have j : ht w.word b < (Charge a D).cost w.word := by
    rw [Charge,offset_cost]; exact (full_lt d.earlier).trans_le (Nat.le_add_right _ _)
  have f₁ := t.first.fullEdge d.access j
  have f₂ := t.second.fullEdge d.access j
  have top' := (t.second.same.topValue d.access.lt).symm.trans d.tip
  obtain ⟨s,f,e⟩ := split_at f₂ (.inl top') f₁.lt.le (t.path 0 (by omega)).lt
  let v : World := ⟨s,u.known⟩
  have h : Future u y v f :=
    ⟨⟨(History.descent_lt e.descent).le,Set.Subset.rfl,e.new⟩,
      History.descent_lt e.descent,e.terminal.symm⟩
  apply Win.back (v:=v) _ e.descent rfl
  apply rest v f (.inl ⟨_,_,t.first,h⟩) (pay_map (t.left.run h)) e.fixed
    (t.second.later.trans_eq e.root.symm)
  have g₀ : A.Has u := g.cross t.second (l.trans j)
  apply g₀.cross (early_landing (v:=v) e top' Set.Subset.rfl f₁)
  rw [← p.agree t.second.same le_rfl]; exact l.trans_eq (t.second.same.height d.access.lt)

end Stopper

#print axioms Stopper.receive

end

end Value

end Run

end OneY.WeakTR
