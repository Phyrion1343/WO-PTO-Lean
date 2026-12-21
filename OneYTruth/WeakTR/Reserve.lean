import OneYTruth.WeakTR.Landing

/-! Finite local spending or a single higher payment, with both views at every allocation. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

def Reserve (w : World) (p : Price) (n b : ℕ) :=
  Line w.word p (n+1) b ∨ ∃ a, top w.word a = 1 ∧ p.up.Owes w.word a b

theorem Reserve.less (h : Reserve w p n b) (l : i ≤ n) : Reserve w p i b :=
  h.imp_left (fun e => e.less (Nat.succ_le_succ l))

theorem Reserve.start (h : Reserve w p.up n b) (j : ℕ) : Reserve w p j b := by
  right
  rcases h with ⟨a,t,k,_⟩|⟨a,t,k⟩
  · exact ⟨_,t,k⟩
  exact ⟨a,t,k.1,down k.2 (Nat.le_succ _)⟩

theorem Reserve.map (e : Reserve w p n b) (h : Image w b v f) :
    Reserve v (p.map f) n (f b) := by
  have l := Nat.lt_succ_self b
  rcases e with m|⟨a,t,k⟩
  · exact .inl (m.move h.map l)
  exact .inr ⟨_,(h.map.tip (k.lt.trans l)).trans t,k.rename h.map l⟩

theorem Reserve.run (e : Reserve w p n b) (h : Future w b v f) :
    Reserve v (p.map f) n v.stop := h.endAt ▸ e.map h.toImage

structure Space (w : World) (p : Price) (n : ℕ) (v : World) (x : ℕ) : Prop where
  step : StrictDescent v.word w.word
  first : Landing w (p.cost w.word) v x
  second : Landing w (p.cost w.word) v v.stop
  one : top v.word x = 1
  path : ∀ r, r < p.cost w.word → anc v.word r x v.stop
  left : Reserve v p n x
  right : Reserve v p n v.stop

theorem Landing.lower (h : Landing w k v x) (l : i ≤ k) : Landing w i v x := by
  obtain ⟨a,e,k,t⟩ := h.pivot
  exact ⟨h.step,h.news,h.same,h.later,⟨_,e,down k l,fun j r => t _ (r.trans_le l)⟩,
    fun u r => h.into u (r.trans_le l)⟩

theorem Reserve.space (h : Reserve w p (n+1) w.stop) {s₀ : Set ℕ} (e : w.known ⊆ s₀) :
    ∃ v x, Space w p n v x ∧ v.known = s₀ := by
  rcases h with ⟨a,t,k,c⟩|⟨a,t,k⟩
  · obtain ⟨u,f,m⟩ := batch k.2 (by decide : 0 < 2)
    let v : World := ⟨u,s₀⟩
    have r : v.stop = f 2 := m.target
    refine ⟨v,f 1,⟨m.step,Landing.atBatch t m e (by decide) (by decide),?_,
      (m.heads 1 (by decide)).trans t,?_,.inl (c.back m (by decide)),?_⟩,rfl⟩
    · rw [r]; exact Landing.atBatch t m e m.pos le_rfl
    · rw [r]; exact fun j l => m.route _ _ _ (by decide) le_rfl l
    rw [r]; exact .inl (c.back m le_rfl)
  obtain ⟨u,f,m⟩ := batch k.2 (Nat.succ_pos (n+1))
  let v : World := ⟨u,s₀⟩
  have r : v.stop = f (n+2) := m.target
  have L : p.cost w.word < p.up.cost w.word := Nat.lt_succ_self _
  have h₀ (j) (b : 0 < j) (l : j ≤ n+2) : Landing w (p.cost w.word) v (f j) :=
    (Landing.atBatch t m e b l).lower L.le
  refine ⟨v,f (n+1),⟨m.step,h₀ _ (Nat.succ_pos _) (Nat.le_succ _),?_,
      (m.heads _ (Nat.le_succ _)).trans t,?_,
      .inl (Line.renew (p:=p) m t k.1 L (Nat.le_succ _)),?_⟩,rfl⟩
  · rw [r]; exact h₀ _ m.pos le_rfl
  · rw [r]; exact fun j l => m.route _ _ _ (Nat.lt_succ_self _) le_rfl (l.trans L)
  rw [r]; exact .inl ((Line.renew (p:=p) m t k.1 L le_rfl).less (Nat.le_succ _))

#print axioms Reserve.space

end Run

end OneY.WeakTR
