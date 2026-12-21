import OneYTruth.WeakTR.Release

/-! The low callback accepts exactly the token for its index and restores the saved user by truncation. -/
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

theorem Pass.image (h : Pass w p v f) (l : b < w.stop) : Image w b v f := by
  obtain ⟨_,_,d,m⟩ := h
  exact (d.image l).comp (m.toImage.short (d.below l).le)

theorem Pass.before (h : Pass w p v f) (l : b < w.stop) : f b < v.stop := by
  obtain ⟨_,_,d,m⟩ := h
  exact (m.map.mono (d.below l)).trans_eq m.endAt

theorem Pass.earlier (h : Pass w p v f) : v.rank < w.rank := by
  obtain ⟨_,_,d,m⟩ := h
  exact m.step.trans d.step

theorem Pass.mono (h : Pass w p v f) : StrictMono f := by
  obtain ⟨_,_,_,m⟩ := h
  exact m.map.mono

def Return (P : Presentation) (k : ℕ) (E : Diagram) (j : ℕ)
    (w : World) (a b : ℕ) :=
  ∀ v f, Future w b v f → ∀ c, Child P k (E.map f) j v c (f a) v.stop → Win P v

theorem Return.move (h : Return P k E j w a b) (e : Image w b v f) :
    Return P k (E.map f) j v (f a) (f b) := by
  intro u g d c l
  rw [Diagram.compose] at l
  exact h _ _ (e.later d) _ l

theorem Return.back (h : Return P k E j w a b) (e : Image w b v id) :
    Return P k E j v a b := by simpa only [Diagram.ident,id_eq] using h.move e

theorem Return.stub (h : Return P k E j w a b) (e : E.ok a) (r : full w.word a b)
    (l : b < w.stop) (m : Reserve w (.lit n) (x+1) w.stop) (u : 3 < n)
    (rest : ∀ v, Landing w n v v.stop → Reserve v (.lit n) x v.stop →
      (recv P ((token P k E a).get j)).Has v → Win P v) : Win P w := by
  have t := (token_ok P k e (r.lt.trans l) j).1
  apply takeArg m ⟨t.recv P,trivial,u⟩ _ t rest
  intro v f p _ d
  change (((token P k E a).map f).get j).Has v at d
  rw [token_map] at d
  have y := p.image l
  apply returnToken d (y.map.allRows r (Nat.lt_succ_self _)) (p.before l)
  intro o g c j₀
  exact h _ _ (y.later g) _ j₀

theorem Diagram.ok.link_bound (e : E.ok a) (j i : ℕ) : (E.link j i).Bound a := by
  intro f g l
  rw [Diagram.link_map,Diagram.link_map,e.fixed l]

theorem Return.awake (h : Return P k E j w a b) (e : E.ok a)
    (r : full w.word a b) (l : b < w.stop) (m : Reserve w (.lit 7) 2 w.stop)
    (t : (priorAll P E (token P k E a) i).Has w) (s : (E.link j i).Has w) : Win P w := by
  apply h.stub e r l m (by decide)
  intro v z m₀ k₀
  have l₀ := (r.lt.trans l).trans_le z.later
  have b₀ := (e.later l₀.le).link_bound j i
  have c₀ := (token_ok P k e l₀ j).1
  have a₀ := (b₀.arr c₀ P)
  have d₀ : (E.link j i).Has v := s.cross z (by change 2 < 7; decide)
  have t₀ : (priorAll P E (token P k E a) i).Has v := t.cross z (by change 6 < 7; decide)
  apply takeArg m₀ ⟨a₀.recv P,by exact ⟨trivial,trivial⟩,by change 5 < 7; decide⟩ _ a₀
  swap
  · intro u g p _ d
    rw [arr_move] at d
    have j₀ := k₀.pass p (by change 3 < 7; decide)
    rw [recv_move] at j₀
    exact d.apply (d₀.pass p (by change 2 < 7; decide)) j₀
  intro u y _ j₀
  have t₁ : (priorAll P E (token P k E a) i).Has u :=
    t₀.cross y (by change 6 < 7; decide)
  apply Has.inst (F:=implications P E (token P k E a) i) t₁ (x:=j) trivial
  simpa only [implications,Diagram.ident,RealName.ident] using j₀

#print axioms Return.awake

end

end Value

end Run

end OneY.WeakTR
