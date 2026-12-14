import OneYTruth.Gap.CompRules

/-! A semantic command produces a tree of justified challenges. Internal
steps can be removed before compiling that tree to a machine. -/
namespace OmegaY.PTO.Gap.Comp
open Challenge
variable {X : Type} [LinearOrder X] {P : ℕ → ℕ → Prop}
  {x y : X} {s t : Set ℕ}

inductive Answer (P : ℕ → ℕ → Prop) : X → Set ℕ → Prop where
  | node {x : X} {s : Set ℕ} (n : ℕ) (ticket : n ∈ s)
      (endpoint : ∀ m, P m n → X) (lt : ∀ m h, endpoint m h < x)
      (next : ∀ m h, Answer P (endpoint m h) (insert m s)) : Answer P x s

theorem Answer.ask (n : ℕ) (ticket : n ∈ s)
    (next : ∀ m, P m n → ∃ y, y < x ∧ Answer P y (insert m s)) : Answer P x s := by
  choose f lt h using next
  exact .node n ticket f lt h

theorem Answer.raise (h : Answer P x s) (l : x ≤ y) : Answer P y s := by
  cases h with
  | node n a e b d => exact .node n a e (fun m p => (b m p).trans_le l) d

theorem Answer.mono (h : Answer P x s) (u : s ⊆ t) : Answer P x t := by
  induction h generalizing t with
  | node n a e b _ ih =>
    exact .node n (u a) e b (fun m r => ih m r (Set.insert_subset_insert u))

def machine (P : ℕ → ℕ → Prop) (e : X) (start : ∀ n, Answer P e {n}) :
    Machine P X (X × Set ℕ) where
  safe w := Answer P w.1 w.2
  tickets w := w.2
  endpoint w := w.1
  fuel _ := 0
  initial n w := w = (e,{n})
  step _ _ := False
  ask w n := n ∈ w.2 ∧ ∀ m, P m n → ∃ x, x < w.1 ∧ Answer P x (insert m w.2)
  reply w _ m u := u.1 < w.1 ∧ u.2 = insert m w.2 ∧ Answer P u.1 u.2
  start n := ⟨_,rfl⟩
  entry := by rintro n _ rfl; exact ⟨start n,rfl⟩
  progress := by
    rintro ⟨x,s⟩ h
    cases h with
    | node n a f l step => exact .inr ⟨n,a,fun m h => ⟨f m h,l m h,step m h⟩⟩
  internal := by rintro _ _ _ ⟨⟩
  reads := by intro _ _ _ a; exact a.1
  available := by
    intro w n _ h m l
    obtain ⟨x,b,y⟩ := h.2 m l
    exact ⟨⟨x,_⟩,b,rfl,y⟩
  accept := by
    rintro _ _ _ _ _ _ _ ⟨a,b,d⟩
    exact ⟨d,b.le,a⟩

end OmegaY.PTO.Gap.Comp
