import OneYTruth.WeakTR.Denote

/-! Agreement at a world only tests calls at strictly smaller words. The bound concerns all relocations, including those above the saved prefix. -/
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

def Same (w : World) (A B : Value) : Prop :=
  A.fee = B.fee ∧ ∀ f v, v.rank ≤ w.rank → ((A.map f).Has v ↔ (B.map f).Has v)

def Like (w : World) (X Y : RealName) := ∀ i, Same w (X.get i) (Y.get i)

theorem Same.refl (w : World) (A : Value) : Same w A A :=
  ⟨rfl,fun _ _ _ => Iff.rfl⟩

theorem Same.lower (h : Same w A B) (e : v.rank ≤ w.rank) : Same v A B :=
  ⟨h.1,fun f _ l => h.2 f _ (l.trans e)⟩

theorem Same.here (h : Same w A B) : A.Has w ↔ B.Has w := by
  simpa only [Value.ident] using h.2 id w le_rfl

theorem Same.map (h : Same w A B) (f) : Same w (A.map f) (B.map f) :=
  ⟨congrArg (Price.map f) h.1,fun g v l => by rw [comp,comp]; exact h.2 _ _ l⟩

theorem Same.program {K J : Test} (e : p = q)
    (h : ∀ v, v.rank < w.rank → ∀ f, K f v ↔ J f v) :
    Same w (Value.program p K) (Value.program q J) := by
  subst q
  refine ⟨rfl,?_⟩
  intro f v l
  rw [program_map,program_map,Has,Has,program_here,program_here]
  have t (x : ℕ) : Stored v x (K.rebase f) ↔ Stored v x (J.rebase f) := by
    exact forall_congr' fun u => forall_congr' fun g => forall_congr' fun d =>
      forall_congr' fun r => forall_congr' fun _ => h u (d.step.trans_le l) _
  constructor
  · rintro ⟨x,o,d,a⟩
    exact ⟨x,o,d,(t x).mp a⟩
  rintro ⟨x,o,d,a⟩
  exact ⟨x,o,d,(t x).mpr a⟩

theorem Same.recv (h : Same w A B) (P : Presentation) :
    Same w (Value.recv P A) (Value.recv P B) :=
  Same.program (congrArg Price.up h.1) (fun _ l f => imp_congr (h.2 f _ l.le) Iff.rfl)

theorem Same.arr {E : Value} (h : Same w A B) (k : Same w C E) (P : Presentation) :
    Same w (Value.arr P A C) (Value.arr P B E) := by
  apply Same.program (by rw [h.1,k.1])
  intro v l f
  exact imp_congr (h.2 _ _ l.le)
    (imp_congr ((((k.map f).recv P).lower l.le).here) Iff.rfl)

theorem Same.all {T : Type} {R : SortData T} {F G : Family R}
    (e : F.fee = G.fee) (g : ∀ f x, Same w (F.body f x) (G.body f x)) (P : Presentation) :
    Same w (universal P F) (universal P G) := by
  apply Same.program (by rw [e])
  intro v l f
  exact forall_congr' fun x => forall_congr' fun _ =>
    imp_congr ((((g f x).recv P).lower l.le).here) Iff.rfl

theorem Like.map (h : Like w X Y) (f : ℕ → ℕ) : Like w (X.map f) (Y.map f) :=
  fun i => (h i).map _

#print axioms Same.all

end

end Value

end Run

end OneY.WeakTR
