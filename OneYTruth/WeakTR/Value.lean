import OneYTruth.WeakTR.Contracts

/-! Semantics of a value with an explicit action on physical names. Incoming parameters and saved environments have different transport rules. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

/-- A value is tested with an explicit relocation of its free names.
The two laws concern the actual word at the landing, not the old diagram. -/
structure Value where
  fee : Price
  give : (ℕ → ℕ) → World → ℕ → Prop
  move : ∀ {f w b v g}, give f w b → Image w b v g → give (g ∘ f) v (g b)
  across : ∀ {f w v b k}, give f w w.stop → Landing w k v b →
    (fee.map f).cost w.word < k → give f v b

namespace Value
variable {A B : Value}
def map (A : Value) (f : ℕ → ℕ) : Value where
  fee := A.fee.map f
  give g := A.give (g ∘ f)
  move a b := A.move a b
  across := by
    intro g w v b k d l m
    rw [Price.compose] at m
    exact A.across d l m

@[simp] theorem ident (A : Value) : A.map id = A := by simp [map]
theorem comp (A : Value) (f g : ℕ → ℕ) : (A.map f).map g = A.map (g ∘ f) := by
  simp only [map,Price.compose]; rfl

def Here (w : World) (x : ℕ) (A : Value) : Prop := A.give id w x
def Has (w : World) (A : Value) : Prop := A.Here w w.stop

theorem Here.move (h : A.Here w x) (m : Image w x v f) : (A.map f).Here v (f x) :=
  A.move (f:=id) (g:=f) h m

theorem Here.run (h : A.Here w x) (m : Future w x v f) : (A.map f).Has v :=
  by unfold Has; rw [← m.endAt]; exact h.move m.toImage

theorem Has.cross (h : A.Has w) (m : Landing w k v x) (l : A.fee.cost w.word < k) :
    A.Here v x := A.across h m (by simpa using l)

def Bound (a : ℕ) (A : Value) := ∀ f g, Prior a f g → A.map f = A.map g

theorem Bound.later (h : A.Bound a) (l : a ≤ b) : A.Bound b :=
  fun _ _ e => h _ _ (e.short l)
theorem Bound.move (h : A.Bound a) (m : StrictMono f) : (A.map f).Bound (f a) := by
  intro g g' e
  rw [comp,comp]
  exact h _ _ fun _ l => e _ (m l)

theorem eq {A B : Value} (h : A.fee = B.fee) (e : ∀ f w x, A.give f w x ↔ B.give f w x) :
    A = B := by
  have m : A.give = B.give := funext fun f => funext fun w => funext fun x => propext (e f w x)
  cases A; cases B; simp_all

def program (p : Price) (K : Test) : Value where
  fee := p
  give f w b := Program w b (p.map f) (K.rebase f)
  move := by
    intro f w b v g h m
    rw [← Price.compose]
    exact h.move m
  across h m l := h.across m l

theorem program_map (K : Test) (p : Price) (f : ℕ → ℕ) :
    (program p K).map f = program (p.map f) (K.rebase f) := by
  refine eq rfl ?_
  intro g w x
  simp only [program,map,Price.compose]
  exact Iff.rfl

theorem program_here (K : Test) (p : Price) :
    (program p K).Here w x ↔ Program w x p K := by
  simp only [Here,program,Price.ident]; exact Iff.rfl

theorem read_program {K : Test} (l : Reads a K)
    (s : ∀ f g, Prior a f g → p.map f = p.map g) : (program p K).Bound a := by
  intro f g e
  rw [program_map,program_map,s _ _ e]
  exact congrArg _ (show K.rebase f = K.rebase g from funext fun h => l _ _ (e.comp h))

theorem invoke {K : Test} (h : (program p K).Has w) (l : 0 < p.cost w.word) :
    ∃ v : World, StrictDescent v.word w.word ∧ v.known = w.known ∧
      Landing w (p.cost w.word) v v.stop ∧ K id v :=
  ((program_here _ _).mp h).run l

#print axioms invoke
end Value

end Run

end OneY.WeakTR
