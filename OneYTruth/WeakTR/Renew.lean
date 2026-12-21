import OneYTruth.WeakTR.CallLeaf

/-! On the callback the two new band tops are strictly lower than the two old band tops. -/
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

def costOf (ψ : Source.Form) := 3*ψ.shape.depth+4

def Convert (P : Presentation) (k : ℕ) (φ : Source.Form) (w : World) :=
  ∀ {σ i a b X}, CompareAt P k σ i w a b → RealName.ok w.stop X →
    Reserve w (ceiling2 a b k) (costOf (inside φ)) w.stop →
    (piece P k φ σ a i X).Has w →
    (recv P (piece P k φ σ b i X)).Has w → Win P w

def Earlier (P : Presentation) (k : ℕ) (φ : Source.Form) (w : World) :=
  ∀ v : World, v.rank < w.rank → Convert P k φ v

theorem Earlier.move (h : Earlier P k φ w) (l : v.rank < w.rank) : Earlier P k φ v :=
  fun _ u => h _ (u.trans l)

theorem ceiling_pass (z : Reserve v ((ceiling2 a b k).map f) n v.stop) :
    Reserve v (ceiling2 (f a) (f b) k) n v.stop := by rwa [ceil_map] at z

theorem rotate (h : CompareAt P k σ i w a b) (e : Earlier P k φ w)
    (z : Reserve w (ceiling2 a b k) 1 w.stop) (g : widthOf φ ≤ k) (t : X.ok w.stop)
    (d : (leafValue P k φ σ a j X).Has w)
    (u : Child P k (Diagram.read σ) j w x a w.stop)
    (v₀ : Child P k (Diagram.read σ) j w y b w.stop)
    (r : (recv P (piece P k φ σ y j X)).Has w) : Win P w := by
  have l := u.active.tier
  have m := v₀.active.tier
  have i₀ := h.left
  have j₀ := h.right
  have cx := u.height
  have cy := v₀.height
  have k₀ : 1 < k := by unfold widthOf at g; omega
  have ax : ht w.word x + k < (ceiling2 a b k).cost w.word := by rw [ceil_cost]; omega
  have by₀ : ht w.word y + k < (ceiling2 a b k).cost w.word := by rw [ceil_cost]; omega
  have b₀ := piece_bound h.ready t l.reach.lt P k φ j
  have c₀ := l.piece_cost P k φ σ j X g
  apply takeArg z ⟨b₀.recv P,c₀.1,c₀.2.trans ax⟩ _ b₀
  · intro v z₁ _ p₁
    have p₂ := ceil_left w.word a b k₀
    exact sendLeaf (d.cross z₁ p₂) (i₀.cross z₁ (by omega))
      (u.cross z₁ i₀.reach.lt (by omega)) p₁ g
  intro v f z₁ q p₁
  have x₀ := u.pass z₁ i₀.reach.lt (by omega)
  have y₀ := v₀.pass z₁ j₀.reach.lt (by omega)
  have cmp : CompareAt P k (lift f σ) j v (f x) (f y) :=
    ⟨x₀.active.tier,y₀.active.tier,z₁.names h.ready,.inl x₀.active,.inl y₀.active⟩
  have r₁ := r.pass z₁ ((m.piece_cost P k φ σ j X g).2.trans by₀)
  rw [recv_move,piece_map] at r₁
  rw [piece_map] at p₁
  have cl : (ceiling2 (f x) (f y) k).cost v.word < (ceiling2 (f a) (f b) k).cost v.word := by
    have := x₀.height
    have := y₀.height
    rw [ceil_cost,ceil_cost]; omega
  have next := (Reserve.toTier (ceiling_pass q) (cmp.left.cap cmp.right k) cl
    (costOf (inside φ)))
  exact e _ z₁.earlier cmp (z₁.real t) next p₁ r₁

#print axioms rotate

end

end Value

end Run

end OneY.WeakTR
