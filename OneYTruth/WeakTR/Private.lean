import OneYTruth.WeakTR.Guarded

/-! Local evidence for a predecessor and for membership in the private induction real. -/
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

/-- Parameters of the coded well-order, kept as two independent real names. -/
structure Diagram where
  dom : RealName
  rel : RealName

namespace Diagram
variable {E : Diagram}

def map (E : Diagram) (f : ℕ → ℕ) : Diagram := ⟨E.dom.map f,E.rel.map f⟩

@[simp] theorem ident (E : Diagram) : E.map id = E := by simp [map]

theorem compose (E : Diagram) (f g) : (E.map f).map g = E.map (g ∘ f) := by
  simp [map,RealName.compose]

def ok (a : ℕ) (E : Diagram) := E.dom.ok a ∧ E.rel.ok a

theorem ok.shift (h : E.ok a) (m : StrictMono f) : (E.map f).ok (f a) :=
  ⟨RealName.sort.shift h.1 m,RealName.sort.shift h.2 m⟩
theorem ok.later (h : E.ok a) (m : a ≤ b) : E.ok b :=
  ⟨RealName.sort.later h.1 m,RealName.sort.later h.2 m⟩
theorem ok.fixed (h : E.ok a) (m : Prior a f g) : E.map f = E.map g :=
  congrArg₂ Diagram.mk (RealName.sort.support h.1 m) (RealName.sort.support h.2 m)

def link (E : Diagram) (j i : ℕ) : Value where
  fee := .lit 2
  give f w b := (E.dom.get j).give f w b ∧ (E.rel.get (Nat.pair j i)).give f w b
  move h d := ⟨(E.dom.get j).move h.1 d,(E.rel.get _).move h.2 d⟩
  across := by
    intro f w v b k h d l
    exact ⟨(E.dom.get j).across h.1 d (by rw [E.dom.small]; exact l),
      (E.rel.get _).across h.2 d (by rw [E.rel.small]; exact l)⟩

theorem link_map (E : Diagram) (j i : ℕ) (f) :
    (E.link j i).map f = (E.map f).link j i := rfl

theorem link_has : (E.link j i).Has w ↔
    (E.dom.get j).Has w ∧ (E.rel.get (Nat.pair j i)).Has w := Iff.rfl

theorem ok.link_move (h : E.ok a) (m : (E.link j i).Has w)
    (d : Fixes w.word v.word w.stop) (l : v.rank ≤ w.rank) (t : w.known ⊆ v.known)
    (b : a ≤ w.stop) (r : a ≤ v.stop) : (E.link j i).Has v :=
  ⟨Has.frozen h.1 m.1 d l t b r,Has.frozen h.2 m.2 d l t b r⟩

end Diagram

abbrev Vault := Relator (Diagram × ℕ × ℕ)
variable {E : Diagram} {R U : Vault}

/-- Initial approximants need not yet respect a change of address. -/
def Stable (R : Vault) (w : World) (E : Diagram) (a i : ℕ) :=
  ∀ v f, Image w a v f → R v (E.map f,f a,i)

theorem Stable.move (h : Stable R w E a i) (m : Image w a v f) :
    Stable R v (E.map f) (f a) i := by
  intro u g l
  rw [Diagram.compose]
  exact h u _ (m.comp l)

def coin (R : Vault) (E : Diagram) (a : ℕ) : RealName where
  get i := {
    fee := .lit 2
    give := fun f w b => f a < b ∧ Stable R w (E.map f) (f a) i
    move := by
      intro f w b v g h d
      rw [← Diagram.compose]
      exact ⟨d.map.mono h.1,h.2.move (d.short h.1.le)⟩
    across := by
      intro f w v b k h d _
      have e := h.2.move (d.image h.1)
      rw [Diagram.ident] at e
      exact ⟨d.below h.1,e⟩ }
  small _ := rfl

theorem coin_map (R : Vault) (E : Diagram) (a : ℕ) (f) :
    (coin R E a).map f = coin R (E.map f) (f a) := by
  apply RealName.eq
  intro i
  simp only [coin,RealName.map,Value.map,Diagram.compose,Price.map,comp_apply]

theorem coin_ok (R : Vault) (h : E.ok a) (l : a < b) : (coin R E a).ok b := by
  intro i
  constructor
  · intro f g t
    change ((coin R E a).map f).get i = ((coin R E a).map g).get i
    rw [coin_map,coin_map,h.fixed (t.short l.le),t _ l]
  intro g t w x _ d v f y u e _ r
  change _ ∧ Stable R w (E.map (id ∘ g)) (g a) i at d
  change f (g a) < y ∧ Stable R v (E.map (f ∘ g)) (f (g a)) i
  rw [← Diagram.compose]
  exact ⟨(u (t l)).trans_le e,d.2.move (r _ (t l))⟩

theorem coin_like (e : ∀ v : World, v.rank ≤ w.rank → R v = U v)
    (E : Diagram) (a : ℕ) : Like w (coin R E a) (coin U E a) := by
  intro i
  refine ⟨rfl,?_⟩
  intro f v l
  apply and_congr Iff.rfl
  exact forall_congr' fun t => forall_congr' fun g => forall_congr' fun m => by
    rw [e _ (m.rank.trans l)]

#print axioms coin_ok
#print axioms coin_like

end

end Value

end Run

end OneY.WeakTR
