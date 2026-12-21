import OneYTruth.WeakTR.BridgeCall

/-! The simultaneous induction statement for positive and negative positions. -/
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

abbrev partAt (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (τ : Store) (ψ : Source.Form) :=
  denote P (contextAt P k φ σ a i τ) ψ

theorem part_map (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (a i : ℕ) (τ : Store) (ψ : Source.Form) (f) :
    (partAt P k φ σ a i τ ψ).map f =
      partAt P k φ (lift f σ) (f a) i (lift f τ) ψ := by rw [partAt,denote_move,context_map]

theorem spent (h : widthOf φ ≤ k) (l : ψ.shape.depth ≤ (inside φ).shape.depth) :
    1+2*ψ.shape.depth+1 < k := by unfold widthOf at h;omega

structure Contextual (P : Presentation) (k : ℕ) (φ : Source.Form) (σ : Store)
    (i : ℕ) (w : World) (a b : ℕ) (τ : Store) : Prop where
  pair : CompareAt P k σ i w a b
  earlier : Earlier P k φ w
  names : ready w.stop τ
  wide : widthOf φ ≤ k

namespace Contextual
variable (ctx : Contextual P k φ σ i w a b τ)
include ctx

theorem swap : Contextual P k φ σ i w b a τ :=
  ⟨ctx.pair.swap,ctx.earlier,ctx.names,ctx.wide⟩

theorem rateL : ht w.word a < (ceiling2 a b k).cost w.word :=
  ceil_left _ _ _ (show 0 < k from Nat.zero_lt_of_lt (Value.wide ctx.wide))

theorem rateR : ht w.word b < (ceiling2 a b k).cost w.word :=
  ceil_right _ _ _ (show 0 < k from Nat.zero_lt_of_lt (Value.wide ctx.wide))

theorem pass (u : Pass w (ceiling2 a b k) v f) :
    Contextual P k φ (lift f σ) i v (f a) (f b) (lift f τ) :=
  ⟨ctx.pair.pass u ctx.rateL ctx.rateR,ctx.earlier.move u.earlier,u.names ctx.names,ctx.wide⟩

theorem cross (u : Landing w ((ceiling2 a b k).cost w.word) v v.stop) :
    Contextual P k φ σ i v a b τ :=
  ⟨ctx.pair.cross u ctx.rateL ctx.rateR,ctx.earlier.move u.step,ctx.names.later u.later,ctx.wide⟩

theorem atNum (r n : ℕ) : Contextual P k φ σ i w a b (putN τ r n) :=
  ⟨ctx.pair,ctx.earlier,ctx.names,ctx.wide⟩

theorem atReal (r : ℕ) (l : X.ok w.stop) : Contextual P k φ σ i w a b (putR τ r X) := by
  refine ⟨ctx.pair,ctx.earlier,⟨?_,ctx.names.2⟩,ctx.wide⟩
  intro j
  simp only [putR,update_apply]
  split
  · exact l
  exact ctx.names.1 _

theorem source : ready w.stop (contextAt P k φ σ a i τ) :=
  context_ready ctx.pair.ready ctx.pair.left.reach.lt ctx.names P k φ i

theorem lhs (l : ψ.shape.depth ≤ (inside φ).shape.depth) :
    (recv P (partAt P k φ σ a i τ ψ)).Fits w (ceiling2 a b k) := by
  have t := ctx.pair.left.cost P k φ σ i τ ψ
  refine ⟨((label P ψ).closed ctx.source).recv P,t.1,?_⟩
  change (partAt P k φ σ a i τ ψ).fee.cost w.word + 1 < _
  have := t.2
  have r := ceil_left w.word a b (spent ctx.wide l)
  unfold partAt
  omega

theorem rhs (l : ψ.shape.depth ≤ (inside φ).shape.depth) :
    (recv P (partAt P k φ σ b i τ ψ)).Fits w (ceiling2 a b k) := by
  obtain ⟨r,t,p⟩ := ctx.swap.lhs l
  refine ⟨r,t,?_⟩
  rw [ceil_cost] at p ⊢
  rwa [max_comm] at p

theorem fitR (l : ψ.shape.depth ≤ (inside φ).shape.depth) :
    (partAt P k φ σ b i τ ψ).Fits w (ceiling2 a b k) :=
  ⟨(label P ψ).closed ctx.swap.source,(ctx.rhs l).2.1,
    (Nat.lt_succ_self _).trans (ctx.rhs l).2.2⟩

theorem fitL (l : ψ.shape.depth ≤ (inside φ).shape.depth) :
    (partAt P k φ σ a i τ ψ).Fits w (ceiling2 a b k) :=
  ⟨(label P ψ).closed ctx.source,(ctx.lhs l).2.1,
    (Nat.lt_succ_self _).trans (ctx.lhs l).2.2⟩

end Contextual

def Fragment (P : Presentation) (k : ℕ) (φ ψ : Source.Form) :=
  ψ.shape.depth ≤ (inside φ).shape.depth →
  ∀ {σ i w a b τ}, Contextual P k φ σ i w a b τ →
    Reserve w (ceiling2 a b k) (costOf ψ) w.stop →
    (partAt P k φ σ a i τ ψ).Has w →
    (recv P (partAt P k φ σ b i τ ψ)).Has w → Win P w

#print axioms Contextual.rhs

end

end Value

end Run

end OneY.WeakTR
