import OneYTruth.WeakTR.BandLimit

/-! A common reserve indexed by the depth bound. Both branches re-establish the entire environment. -/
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

open OmegaY.PTO.Gap.Aux Source ACA

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

def Charge (a D : ℕ) := offset a (2*D+2)
def Fuel (a D n : ℕ) (w : World) := Reserve w (Charge a D) n w.stop

theorem Fuel.lower (m : Fuel a D n w) (l : j ≤ n) : Fuel a D j w := Reserve.less m l

def Shift (w : World) (a D : ℕ) (v : World) (f : ℕ → ℕ) :=
  Pass w (Charge a D) v f ∨ (f = id ∧ Landing w ((Charge a D).cost w.word) v v.stop)

theorem Shift.mono (m : Shift w a D v f) : StrictMono f := by
  rcases m with ⟨u,x,_,h⟩|⟨rfl,_⟩
  · exact h.map.mono
  exact strictMono_id

theorem Shift.news (m : Shift w a D v f) : w.known ⊆ v.known := by
  rcases m with ⟨u,x,l,h⟩|⟨_,h⟩
  · exact l.news.trans h.news
  exact h.news

theorem Shift.has (m : Shift w a D v f) (r : A.Has w)
    (b : A.fee.cost w.word < (Charge a D).cost w.word) : (A.map f).Has v := by
  rcases m with t|⟨rfl,t⟩
  · exact r.pass t b
  rw [Value.ident]; exact r.cross t b

theorem Shift.image (m : Shift w a D v f) (l : i < w.stop) : Image w i v f := by
  rcases m with ⟨u,x,d,h⟩|⟨rfl,k⟩
  · exact (d.image l).comp (h.toImage.short (d.below l).le)
  exact k.image l

theorem Shift.higher (m : Shift w a D v f) : f w.stop ≤ v.stop := by
  rcases m with ⟨u,x,d,h⟩|⟨rfl,k⟩
  · exact (h.map.mono.monotone d.later).trans_eq h.endAt
  exact k.later

theorem Safe.advance (h : Safe w a σ) (m : Shift w a D v f) : Safe v (f a) (lift f σ) := by
  have g := h.2.2.1
  have z := m.image g.lt
  refine ⟨(h.1.move m.mono).later m.higher,h.2.1.trans (z.map.taller (Nat.lt_succ_self _)),?_,
    fun i => (h.2.2.2 i).move z.map (Nat.lt_succ_self _)⟩
  have r : ht w.word a < (Charge a D).cost w.word := by rw [Charge,offset_cost]; omega
  rcases m with ⟨u,x,t,l⟩|⟨rfl,t⟩
  · rw [← l.endAt]
    exact l.map.allRows (t.fullEdge g r) (Nat.lt_succ_self _)
  exact t.fullEdge g r

theorem Safe.sub (h : Safe w a σ) (ν : Names) : Safe w a (σ.subst ν) :=
  ⟨h.1.sub ν,h.2.1,h.2.2.1,fun i => h.2.2.2 (ν.ord i)⟩

theorem Safe.fits (h : Safe w a σ) (P : Presentation) (δ : Bool) (e : φ.shape.depth ≤ D) :
    (Signed P (denote P σ φ) δ).Fits w (Charge a D) := by
  obtain ⟨s,l⟩ := h.level P φ
  have r : (denote P σ φ).fee.At w.word w.stop :=
    Price.modify (s:=w.word) s (fun _ t _ => extend t h.2.2.1)
  have b : (denote P σ φ).Bound w.stop := (label P φ).closed h.1
  cases δ with
  | true =>
    refine ⟨b,r,?_⟩
    rw [Signed,Charge,offset_cost]; omega
  | false =>
    refine ⟨b.recv P,r,?_⟩
    rw [Signed,recv_fee,Price.cost,Charge,offset_cost]; omega

def Owns (P : Presentation) (w : World) (σ : Store) (δ : Bool) (φ : Source.Form) :=
  (Signed P (denote P σ φ) δ).Has w

theorem Owns.move (d : Owns P w σ δ φ) (h : Safe w a σ) (e : φ.shape.depth ≤ D)
    (m : Shift w a D v f) : Owns P v (lift f σ) δ φ := by
  have x := m.has d (h.fits P δ e).2.2
  rw [Signed.mapEq,denote_move] at x
  exact x

#print axioms Safe.advance
#print axioms Owns.move

end

end Value

end Run

end OneY.WeakTR
