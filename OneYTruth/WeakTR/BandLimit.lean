import OneYTruth.WeakTR.Denote

/-! Every class price lies at a fixed distance below a common full ancestor Q. -/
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

def offset (a : ℕ) : ℕ → Price
  | 0 => .rent a
  | i+1 => (offset a i).up

@[simp] theorem offset_cost (s : ZeroY.Expr) (a i : ℕ) :
    (offset a i).cost s = ht s a + i := by
  induction i with
  | zero => rfl
  | succ i a => simp only [offset,Price.cost,a,Nat.add_assoc]

@[simp] theorem offset_map (f : ℕ → ℕ) (a i : ℕ) :
    (offset a i).map f = offset (f a) i := by
  induction i with
  | zero => rfl
  | succ i h => simp only [offset,Price.map,h]

@[simp] theorem offset_at (s : ZeroY.Expr) (a i x : ℕ) :
    (offset a i).At s x ↔ full s a x := by
  induction i with
  | zero => rfl
  | succ i h => exact h

/-- All further copies can only increase the distance from Q when
the earlier price is supported below Q. -/
structure Under (s : ZeroY.Expr) (a : ℕ) (p : Price) : Prop where
  anchors : p.At s a
  low : p.cost s ≤ ht s a

theorem Under.move (h : Under s a p) (e : Carry s u n f) (l : a < n) :
    Under u (f a) (p.map f) := by
  refine ⟨h.anchors.rename e l,?_⟩
  have q : ∀ p : Price, ∀ i, p.At s a → p.cost s+i ≤ ht s a →
      (p.map f).cost u+i ≤ ht u (f a) := by
    intro b
    induction b with
    | lit => exact fun _ _ v => v.trans (e.taller l)
    | rent => exact fun _ t v => e.room t v l
    | join p q i j =>
      intro k r t
      simp only [Price.map,Price.cost,← max_add_add_right,max_le_iff] at t ⊢
      exact ⟨i k r.1 t.1,j k r.2 t.2⟩
    | up p i =>
      intro k r t
      simp only [Price.map,Price.cost,Nat.add_assoc] at t ⊢
      exact i _ r t
  exact q p 0 h.anchors h.low

def Safe (w : World) (a : ℕ) (σ : Store) :=
  ready w.stop σ ∧ 2 ≤ ht w.word a ∧ full w.word a w.stop ∧
    ∀ j, Under w.word a (σ.ord j).fee

def denote (P : Presentation) (σ : Store) (φ : Source.Form) := (label P φ).val σ

def Signed (P : Presentation) (A : Value) : Bool → Value
  | true => A
  | false => recv P A

theorem Signed.mapEq (P : Presentation) (A : Value) (δ f) :
    (Signed P A δ).map f = Signed P (A.map f) δ := by cases δ <;> simp [Signed,recv_move]

theorem denote_move (P : Presentation) (σ : Store) (φ : Source.Form) (f) :
    (denote P σ φ).map f = denote P (lift f σ) φ := (label P φ).natural σ f

theorem Safe.level (h : Safe w a σ) (P : Presentation) (φ : Source.Form) :
    (denote P σ φ).fee.At w.word a ∧
      (denote P σ φ).fee.cost w.word ≤ ht w.word a + 2*φ.shape.depth := by
  induction φ with
  | atom p =>
    have ord := h.2.2.2
    have lo := h.2.1
    cases p with
    | call j t u =>
      simp only [denote,label,atom,ClassName.grade,Price.ident]
      exact ⟨(ord _).anchors,(ord _).low.trans (Nat.le_add_right _ _)⟩
    | _ =>
      simp only [denote,label,atom,Meaning.const,truth_fee,RealName.small]
      exact ⟨trivial,lo.trans (Nat.le_add_right _ _)⟩
  | imp φ ψ ih jh =>
    change _ ∧ max ((denote P σ φ).fee.cost w.word) ((denote P σ ψ).fee.cost w.word+1)+1 ≤
      ht w.word a + 2 * (max φ.shape.depth ψ.shape.depth + 1)
    exact ⟨⟨ih.1,jh.1⟩,by omega⟩
  | all s i φ ih =>
    cases s with
    | num | set =>
      change _ ∧ (denote P σ φ).fee.cost w.word + 1 + 1 ≤ ht w.word a + 2*(φ.shape.depth+1)
      exact ⟨ih.1,by omega⟩
    | ord =>
      simp only [denote,label,Meaning.const,truth_fee]
      exact ⟨trivial,h.2.1.trans (Nat.le_add_right _ _)⟩

#print axioms Safe.level

end

end Value

end Run

end OneY.WeakTR
