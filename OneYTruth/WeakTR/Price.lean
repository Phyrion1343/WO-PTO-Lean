import OneYTruth.WeakTR.Passage

/-! A call may depend on several full ancestors. Prices are evaluated in the actual word. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

inductive Price where
  | lit (r : ℕ)
  | rent (a : ℕ)
  | join (p q : Price)
  | up (p : Price)

namespace Price
variable {p q : Price}

def cost (s : ZeroY.Expr) : Price → ℕ
  | .lit i => i
  | .rent a => ht s a
  | .join p q => max (p.cost s) (q.cost s)
  | .up p => p.cost s + 1

def anchors (P : ℕ → Prop) : Price → Prop
  | .lit _ => True
  | .rent a => P a
  | .join p q => p.anchors P ∧ q.anchors P
  | .up p => p.anchors P

def map (f : ℕ → ℕ) : Price → Price
  | .lit r => .lit r
  | .rent a => .rent (f a)
  | .join p q => .join (p.map f) (q.map f)
  | .up p => .up (p.map f)

@[simp] theorem ident (p : Price) : p.map id = p := by induction p <;> simp_all [map]
theorem compose (p : Price) (f g : ℕ → ℕ) : (p.map f).map g = p.map (g ∘ f) := by
  induction p <;> simp_all [map]

theorem modify {P Q : ℕ → Prop} (h : p.anchors P)
    (m : ∀ a, P a → ht s a ≤ p.cost s → Q a) : p.anchors Q := by
  induction p with
  | lit => trivial
  | rent a => exact m a h le_rfl
  | join p q a b => exact ⟨a h.1 (fun i e l => m _ e (l.trans (le_max_left _ _))),
      b h.2 (fun i e l => m _ e (l.trans (le_max_right _ _)))⟩
  | up p a => exact a h (fun i e l => m _ e (l.trans (Nat.le_succ _)))

theorem ren {P : ℕ → Prop} (p : Price) (f : ℕ → ℕ) :
    (p.map f).anchors P ↔ p.anchors (P ∘ f) := by
  induction p <;> simp_all [anchors,map]

def At (s : ZeroY.Expr) (x : ℕ) (p : Price) := p.anchors (fun a => full s a x)
def Owes (s : ZeroY.Expr) (x y : ℕ) (p : Price) :=
  p.At s x ∧ anc s (p.cost s) x y

theorem At.before (h : p.At s y) (e : anc s j x y) (l : p.cost s < j) : p.At s x :=
  Price.modify (s:=s) h fun _ w k => full_before w e (k.trans_lt l)

theorem At.extend (h : p.At s x) (e : anc s j x y) (l : p.cost s ≤ j) : p.At s y :=
  Price.modify (s:=s) h fun _ w k => w.trans (down e (k.trans l))

theorem At.rename (h : p.At s x) (m : Carry s u n f) (l : x < n) :
    (p.map f).At u (f x) :=
  (ren _ _).mpr (Price.modify (s:=s) h fun _ w _ => m.allRows w l)

theorem At.agree (h : p.At s x) (d : Fixes s u n) (l : x ≤ n) : p.cost s = p.cost u := by
  induction p with
  | lit => rfl
  | rent a => exact d.height ((show full s a x from h).lt.trans_le l)
  | join p q i j => exact congrArg₂ max (i h.1) (j h.2)
  | up p i => exact congrArg Nat.succ (i h)

theorem Owes.lt (h : p.Owes s x y) : x < y := h.2.lt
theorem Owes.atEnd (h : p.Owes s x y) : p.At s y := h.1.extend h.2 le_rfl

theorem Owes.rename (h : p.Owes s x y) (m : Carry s u n f) (l : y < n) :
    (p.map f).Owes u (f x) (f y) := by
  refine ⟨h.1.rename m (h.lt.trans l),?_⟩
  have e : ∀ (p : Price) (k : ℕ), p.At s x → anc s (p.cost s+k) x y →
      anc u ((p.map f).cost u+k) (f x) (f y) := by
    intro a
    induction a with
    | lit => exact fun _ _ b => m.link b l
    | rent => exact fun _ w b => m.toll w b l
    | join p q i j =>
      intro k w b
      simp only [map,cost, ← max_add_add_right] at b ⊢
      rcases le_total (cost u (map f p)+k) (cost u (map f q)+k) with d|d
      · rw [max_eq_right d]; exact j k w.2 (down b (le_max_right _ _))
      rw [max_eq_left d]; exact i k w.1 (down b (le_max_left _ _))
    | up p i =>
      intro k w b
      simp only [map,cost,Nat.add_assoc] at b ⊢
      exact i _ w b
  exact e p 0 h.1 h.2

#print axioms Owes.rename
end Price

end Run

end OneY.WeakTR
