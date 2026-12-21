import OneYTruth.WeakTR.IssuerProof

/-! First entry uses the public panel, an actual induction test and a spare column. -/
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

variable {e : Entry}

theorem Issuer.callTest (h : Issuer w E a x y)
    (r : Reserve w (.lit 13) 4 w.stop) (t : (indAll P E).Has w)
    (m : Return P k E j w a b) (g : full w.word a b) (z : b < w.stop) : Win P w := by
  have u := token_ok P k h.ready h.before
  have q := progressive_bound (h.ready.later h.before.le) u P
  have v : (itemAll P (token P k E a)).Bound w.stop := by
    intro f g s
    rw [item_map,item_map,show (token P k E a).map f = (token P k E a).map g from
      RealName.sort.support u s]
  have p := q.arr v P
  apply takeArg r ⟨p.recv P,by exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,
    by change 11 < 13; decide⟩ _ p
  · intro o d _ l
    have t₀ : (indAll P E).Has o := t.cross d (by change 12 < 13; decide)
    apply Has.inst (F:=indTests P E) t₀ (x:=token P k E a)
      (RealName.sort.later u d.later)
    simpa only [indTests,Diagram.ident] using l
  intro o f d s j₀
  rw [arr_move,progressive_map,item_map,token_map] at j₀
  have q₀ := d.image z
  exact (h.pass d (by change 0 < 13; decide)).allItems (n:=0) s j₀ (m.move q₀)
    (q₀.map.allRows g (Nat.lt_succ_self _)) (d.before z)

theorem firstTest (d : Usable w.word e b) (l : anc w.word 13 b w.stop)
    (r : anc w.word 0 b c) (u : c < w.stop) (h : E.ok e.z) (t : (indAll P E).Has w)
    (m : Return P k E j w e.T b) : Win P w := by
  obtain ⟨s,x,y,f,q,a⟩ := launch d l r u (show 0 < 5 by decide)
  let v : World := ⟨s,w.known⟩
  have j₀ : v.known = w.known := rfl
  have v₀ : v.rank < w.rank := History.descent_lt a.step
  have z : w.stop ≤ v.stop := by
    exact (a.first.symm.trans_lt ((a.archive.mono d.charge.lt).trans
      (a.fresh.trans (a.work.order.trans (a.past.trans_le
      (a.order.monotone (Nat.zero_le 5))))))).le.trans_eq a.endAt.symm
  have k₀ : Landing w 13 v v.stop := by
    have q₀ : ∀ {i j}, anc w.word i j w.stop → i < 13 → anc v.word i j v.stop := by
      intro i j p q₁
      change anc s i j (last s)
      rw [a.endAt]
      exact a.receive p q₁ _ le_rfl
    have d₀ := d.charge.trans l
    exact ⟨v₀,Set.Subset.rfl,a.keep,z,⟨e.z,d.topZ,d₀,fun _ i => q₀ (down d₀ i.le) i⟩,q₀⟩
  have pack : Image w b v f := ⟨v₀.le,Set.Subset.rfl,a.archive⟩
  have eqE : E.map f = E := (h.fixed (g:=id) a.fixed).trans E.ident
  have t₀ : (indAll P (E.map f)).Has v := by
    rw [eqE]; exact t.cross k₀ (by change 12 < 13; decide)
  have stock (i) (u : i ≤ 5) : Line s (.lit 13) i (q i) := by
    induction i with
    | zero => trivial
    | succ i ih =>
      have hj := Nat.le_of_succ_le u
      exact ⟨_,a.head i hj,⟨trivial,a.route (Nat.lt_succ_self _) u le_rfl⟩,ih hj⟩
  have fuel : Reserve v (.lit 13) 4 v.stop := by
    left
    change Line s (.lit 13) 5 (last s)
    rw [a.endAt]; exact stock _ le_rfl
  have before := d.link.lt.trans d.main.lt
  have who : Issuer v (E.map f) (f e.T) x y := by
    refine ⟨(h.later before.le).shift a.archive.mono,
      (d.high.trans (full_lt d.main)).trans_le
        (a.archive.taller (Nat.lt_succ_of_le d.reach.lt.le)),a.work,?_⟩
    change anc s 0 y (last s)
    rw [a.endAt]
    exact a.floor _ le_rfl
  apply Win.back _ a.step j₀
  exact who.callTest fuel t₀ (m.move pack) a.saved.reach
    (a.fresh.trans (a.work.order.trans who.active.lt))

#print axioms firstTest

end

end Value

end Run

end OneY.WeakTR
