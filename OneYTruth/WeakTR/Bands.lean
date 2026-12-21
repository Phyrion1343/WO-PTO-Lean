import OneYTruth.WeakTR.Bank

/-! Two simultaneous price bounds. Neither parent has to dominate the other. -/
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

open Source.Book

variable {Z W : ClassName}

def widthOf (φ : Source.Form) := 2*(inside φ).shape.depth + 6

def ceiling2 (a b k : ℕ) := (offset a k).join (offset b k)

theorem ceil_map (a b k : ℕ) (f) :
    (ceiling2 a b k).map f = ceiling2 (f a) (f b) k := by simp [ceiling2,Price.map]

theorem ceil_cost (a b k : ℕ) (s : ZeroY.Expr) :
    (ceiling2 a b k).cost s = max (ht s a+k) (ht s b+k) := by simp [ceiling2,Price.cost]

structure Tier (w : World) (a : ℕ) : Prop where
  reach : full w.word a w.stop
  high : 13 < ht w.word a

theorem Gate.tier (h : Gate P k E i w a w.stop) : Tier w a := ⟨h.reach,h.2.1⟩

theorem Tier.cross (h : Tier w a) (z : Landing w r v v.stop) (l : ht w.word a < r) :
    Tier v a := ⟨z.fullEdge h.reach l,h.high.trans_eq (z.same.height h.reach.lt)⟩

theorem Tier.pass (h : Tier w a) (z : Pass w p v f) (l : ht w.word a < p.cost w.word) :
    Tier v (f a) := by
  obtain ⟨u,b,d,r⟩ := z
  have t := d.fullEdge h.reach l
  refine ⟨?_,(h.high.trans_eq (d.same.height h.reach.lt)).trans_le
    (r.map.taller (Nat.lt_succ_of_le t.lt.le))⟩
  rw [← r.endAt]
  exact r.map.allRows t (Nat.lt_succ_self _)

theorem Child.cross (h : Child P k E i w c a w.stop) (z : Landing w r v v.stop)
    (l : a < w.stop) (j : ht w.word c < r) : Child P k E i v c a v.stop :=
  ⟨h.active.cross z j,keep_full z.same l h.reach,by
    rw [← show ht w.word c = ht v.word c from z.same.height (h.reach.lt.trans l),
      ← show ht w.word a = ht v.word a from z.same.height l]
    exact h.height⟩

theorem Child.pass (h : Child P k E i w c a w.stop) (z : Pass w p v f)
    (l : a < w.stop) (j : ht w.word c < p.cost w.word) :
    Child P k (E.map f) i v (f c) (f a) v.stop :=
  ⟨h.active.pass z j,(z.image l).map.allRows h.reach (Nat.lt_succ_self _),
    (z.image l).map.room h.reach h.height (Nat.lt_succ_self _)⟩

theorem Child.extend (h : Child P k E i w c a w.stop) (g : full w.word a b) :
    Child P k E i w c b w.stop :=
  ⟨h.active,Seed.extend h.reach g,h.height.trans (full_lt g).le⟩

theorem Reserve.toTier (m : Reserve w p n w.stop) (h : q.At w.word w.stop)
    (l : q.cost w.word < p.cost w.word) (j : ℕ) : Reserve w q j w.stop := by
  right
  rcases m with ⟨a,t,s,_⟩|⟨a,t,s⟩
  · exact ⟨a,t,h.before s.2 l,down s.2 l⟩
  exact ⟨a,t,h.before s.2 (l.trans (Nat.lt_succ_self _)),down s.2 (Nat.le_succ_of_le l)⟩

theorem Tier.cap (u : Tier w a) (v : Tier w b) (k : ℕ) :
    (ceiling2 a b k).At w.word w.stop := by
  exact ⟨(offset_at _ _ _ _).mpr u.reach,(offset_at _ _ _ _).mpr v.reach⟩

theorem Tier.family (t : Tier w a) (P : Presentation) (φ : Source.Form) (k i : ℕ) (σ : Store) :
    let Z := restrictTo (Diagram.read σ) (keyClass P k φ σ a) i
    Z.fee.At w.word w.stop ∧ Z.fee.cost w.word ≤ ht w.word a + 1 := by
  exact ⟨⟨trivial,t.reach⟩,max_le ((show 2 ≤ 13 by decide).trans
    (t.high.le.trans (Nat.le_succ _))) le_rfl⟩

theorem Pass.higher (z : Pass w p v f) : f w.stop ≤ v.stop := by
  obtain ⟨_,_,k,m⟩ := z
  exact (m.map.mono.monotone k.later).trans_eq m.endAt

theorem Pass.names (z : Pass w p v f) (h : ready w.stop σ) : ready v.stop (lift f σ) :=
  (h.move z.mono).later z.higher

theorem Pass.real (z : Pass w p v f) (e : X.ok w.stop) : (X.map f).ok v.stop :=
  (e.shift z.mono).later z.higher

#print axioms Child.pass
#print axioms Reserve.toTier

end

end Value

end Run

end OneY.WeakTR
