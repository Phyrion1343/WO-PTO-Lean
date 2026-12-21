import OneYTruth.WeakTR.Conversion

/-! Keeping the public tier high enough for any one traversal of the defining formula. -/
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

variable {e : Entry}

structure Public (w : World) (a D : ℕ) (σ : Store) (φ : Source.Form) (b : ℕ) : Prop where
  base : Safe w a σ
  panel : ∃ e, Usable w.word e a ∧ (Diagram.read σ).ok e.z ∧ e.T = b
  room : ht w.word b + 6 ≤ ht w.word a
  depth : (inside φ).shape.depth ≤ D
  valid : Body φ

namespace Public
variable (pub : Public w a D σ φ b)
include pub

theorem reaches : full w.word b a := by
  obtain ⟨e,t,_,rfl⟩ := pub.panel
  exact t.reach

theorem tier : Tier w b := by
  obtain ⟨e,t,_,p⟩ := pub.panel
  rw [← p]
  exact ⟨Seed.extend t.reach pub.base.2.2.1,t.high.trans (full_lt t.main)⟩

theorem limit : ht w.word b + widthOf φ < (Charge a D).cost w.word := by
  have := pub.room
  have := pub.depth
  rw [Charge,offset_cost,widthOf];omega

theorem move (t : Travel w a D v f) : Public v (f a) D (lift f σ) φ (f b) := by
  have m := (t.image pub.base.2.2.1.lt).map
  refine ⟨pub.base.travel t,?_,m.room pub.reaches pub.room (Nat.lt_succ_self _),
    pub.depth,pub.valid⟩
  obtain ⟨e,h,o,rfl⟩ := pub.panel
  exact ⟨_,m.entry h (Nat.lt_succ_self _),o.shift t.mono,rfl⟩

theorem openGate (u : Owns P w σ true wellOrder)
    (l : 6 ≤ D) (h : wellOrder.shape.depth ≤ D) (c : Fuel a D (n+48) w) (i : ℕ)
    (body : ∀ v f, Travel w a D v f → Fuel (f a) D n v →
      ∀ r, Child P (widthOf φ) (Diagram.read (lift f σ)) i v r (f b) v.stop → Win P v) :
    Win P w := by
  obtain ⟨e,t,o,rfl⟩ := pub.panel
  exact openFromOrder pub.base h l c u (t.transfer pub.base.2.2.1 (full_lt t.reach).le)
    t.reach.lt o body

theorem funding (p : Fuel a D n w) (cp : CompareAt P (widthOf φ) σ i w x y)
    (u : ht w.word x ≤ ht w.word b) (v : ht w.word y ≤ ht w.word b) :
    Reserve w (ceiling2 x y (widthOf φ)) (costOf (inside φ)) w.stop := by
  apply Reserve.toTier p (cp.left.cap cp.right _) _ _
  have := pub.limit
  rw [ceil_cost]
  omega

theorem foldBack (p : Fuel a D 1 w) (t : X.ok w.stop)
    (r : (piece P (widthOf φ) φ σ b i X).Has w)
    (z : (recv P (leafValue P (widthOf φ) φ σ b i X)).Has w) : Win P w := by
  have l := pub.limit
  have d : 2 < widthOf φ := wide le_rfl
  have r₀ := (pub.tier.piece_cost P (widthOf φ) φ σ i X le_rfl).2
  have r₁ : (piece P (widthOf φ) φ σ b i X).fee.cost w.word < (Charge a D).cost w.word :=
    (Nat.lt_succ_self _).trans (r₀.trans l)
  apply storeLeaf (i:=i) (φ:=φ) (k:=widthOf φ) pub.base.1 t pub.tier p (by omega)
  · intro v f g c y m r₂
    have p₀ := pub.move (.one (.inl g))
    have cp : CompareAt P (widthOf φ) (lift f σ) i v (f b) y :=
      ⟨p₀.tier,m.active.tier,p₀.base.1,.inr m.reach,.inl m.active⟩
    have r₃ := r.pass g r₁
    rw [piece_map] at r₃
    exact convertAt P le_rfl pub.valid.1 v cp (g.real t)
      (p₀.funding (pay_map c) cp le_rfl (full_lt m.reach).le) r₃ r₂
  intro v g _ u
  exact Has.send (z.cross g (show ht w.word b + 1 + 1 < _ from by omega)) u

end Public

#print axioms Public.foldBack

end

end Value

end Run

end OneY.WeakTR
