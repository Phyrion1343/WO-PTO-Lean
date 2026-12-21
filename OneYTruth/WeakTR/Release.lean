import OneYTruth.WeakTR.Gate

/-! Issue a new token from a supplied progress premise. The stored premise belongs to the early copy. -/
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

structure Issuer (w : World) (E : Diagram) (a x y : ℕ) : Prop where
  ready : E.ok a
  high : 13 < ht w.word a
  pair : Duo w.word a x y
  active : anc w.word 0 y w.stop

namespace Issuer
variable (h : Issuer w E a x y)
include h
theorem before : a < w.stop := h.pair.start.trans (h.pair.order.trans h.active.lt)

theorem cross (e : Landing w r v v.stop) (z : 0 < r) : Issuer v E a x y :=
  ⟨h.ready,h.high.trans_eq (e.same.height h.before),
   (carry_fixed e.same).pair h.pair h.active.lt,e.into h.active z⟩

theorem pass (e : Pass w p v f) (z : 0 < p.cost w.word) :
    Issuer v (E.map f) (f a) (f x) (f y) := by
  obtain ⟨u,b,d,l⟩ := e
  have t := d.into h.active z
  have r := Nat.lt_succ_of_le t.lt.le
  refine ⟨h.ready.shift l.map.mono,
    (h.high.trans_eq (d.same.height h.before)).trans_le
      (l.map.taller ((h.pair.start.trans h.pair.order).trans r)),
    l.map.pair ((carry_fixed d.same).pair h.pair h.active.lt) r,?_⟩
  rw [← l.endAt]
  exact l.map.link t (Nat.lt_succ_self _)

theorem release (r : Reserve w (.lit 8) n w.stop)
    (d : (priorAll P E (token P k E a) i).Has w)
    (j : (recv P ((token P k E a).get i)).Has w) : Win P w := by
  have pay : ∃ c, top w.word c = 1 ∧ anc w.word 8 c w.stop := by
    rcases r with ⟨c,t,m,_⟩|⟨c,t,m⟩
    · exact ⟨c,t,m.2⟩
    exact ⟨c,t,down m.2 (show 8 ≤ 8+1 by decide)⟩
  obtain ⟨c,t,m⟩ := pay
  obtain ⟨u,q,b⟩ := batch m (show 0 < 5 by decide)
  let v : World := ⟨u,w.known⟩
  have door (l) (p : 0 < l) (e : l ≤ 5) : Landing w 8 v (q l) :=
    Landing.atBatch t b Set.Subset.rfl p e
  have record : Filed v (q 3) (archive P (ledger P k) E a i) := by
    intro s f l
    have fuel : Reserve v (.lit 7) 2 (q 3) :=
      Or.inl (Line.renew (p:=.lit 7) b t trivial (show 7 < 8 by decide) (by decide))
    have got := (d.cross (door 3 (by decide) (by decide))
      (show 6 < 8 by decide)).run l
    rw [prior_map,token_map] at got
    exact ⟨fuel.run l,got⟩
  have j₀ := j.cross (door 4 (by decide) (by decide)) (show 3 < 8 by decide)
  have r₀ := (door 3 (by decide) (by decide)).into h.active (by decide)
  have l₀ : q 4 < v.stop := (b.order (show 4 < 5 by decide)).trans_eq b.target.symm
  have m₀ : anc v.word 0 y v.stop := by
    change anc u 0 y (last u)
    rw [b.target]
    exact b.arrived h.active (by decide) (by decide) le_rfl
  obtain ⟨o,f,r₁,t₁,l₁,p₁⟩ := issueReceipt (w:=v) (b.carry.pair h.pair h.active.lt)
    r₀ (b.order (show 3 < 4 by decide)) l₀ m₀ k record
  apply Win.back _ b.step (show v.known = w.known from rfl)
  apply Win.back _ r₁.descent t₁
  have j₁ := j₀.run l₁
  rw [recv_move] at j₁
  apply j₁.send
  change (((token P k E a).map f).get i).Has o
  have freeze : E.map f = E := (h.ready.fixed (g:=id) r₁.fixed).trans E.ident
  rw [token_map,freeze,token_iff]
  have al := (h.pair.start.trans h.pair.order).trans m₀.lt
  have high := (h.high.trans_eq (b.stays.height h.before)).trans_eq (r₁.early.height al)
  exact ⟨(l₁.map.mono (b.lt_new h.before (by decide : 0 < 4))).trans_eq l₁.endAt,
    a,x,y,q 3,h.ready,high,p₁⟩
end Issuer

#print axioms Issuer.release

end

end Value

end Run

end OneY.WeakTR
