import OneY.PairPTO.ThresholdStage
import OneYTruth.BareGap.RibbonCopy

/-! Immutable names for columns. Every admissible request is paid
at the highest available row of its chosen band. Row one on band zero
is reserved for moving the sentinel. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)

structure Batch (s m : ℕ) where
  width : ℕ
  D : Scores
  valid : Scores.Ready s m width D
  pos : ℕ → ℕ
  slot : ∀ {x}, x < width → pos x < width
  unique : ∀ {x y}, x < width → y < width → pos x = pos y → x = y
  onto : ∀ {i}, i < width → ∃ x, x < width ∧ pos x = i

variable {s m : ℕ}
namespace Batch

def seed (s m : ℕ) : Batch s m where
  width := m
  D := Scores.initial
  valid := Scores.ready_initial _ _
  pos := id
  slot := id
  unique := fun _ _ e => e
  onto := fun h => ⟨_,h,rfl⟩

def Before (s : Batch s m) (x y : ℕ) :=
  x < s.width ∧ y < s.width ∧ s.pos x < s.pos y

variable {bands : ℕ} (s : Batch bands m) (a : Request)

def Allowed := s.Before a.c a.u ∧ a.k < bands ∧
    (if a.k = 0 then 1 else 0) < s.D a.k (s.pos a.c) (s.pos a.u)

instance : Decidable (s.Allowed a) := by unfold Allowed Before; infer_instance

def cost := s.D a.k (s.pos a.c) (s.pos a.u) - 1

theorem paid (h : s.Allowed a) : s.cost a + 1 ≤ s.D a.k (s.pos a.c) (s.pos a.u) := by
  unfold cost
  have := h.2.2
  omega

def newPos (x : Nat) : Nat :=
  if x < s.width then Price.old (s.pos a.c) (s.pos a.u) (s.pos x)
  else s.pos a.c + (x - s.width)

def fire (h : s.Allowed a) : Batch bands m where
  width := s.width + (s.pos a.u - s.pos a.c)
  D := Scores.copy s.D (s.pos a.c) (s.pos a.u) a.k (s.cost a)
  valid := s.valid.copy h.1.2.2 (s.slot h.1.2.1) h.2.1 (s.paid a h)
  pos := s.newPos a
  slot := by
    intro x hx
    have hu := s.slot h.1.2.1
    unfold newPos
    split
    · next h => exact Price.old_lt (s.slot h)
    · omega
  unique := by
    intro x y hx hy e
    have hcu := h.1.2.2
    have hu := s.slot h.1.2.1
    unfold newPos Price.old at e
    by_cases h₁ : x < s.width
    · by_cases h₂ : y < s.width
      · apply s.unique h₁ h₂
        (repeat' split at e) <;> omega
      · (repeat' split at e) <;> omega
    · (repeat' split at e) <;> omega
  onto := by
    intro i hi
    have hcu := h.1.2.2
    have hu := s.slot h.1.2.1
    by_cases h₁ : i < s.pos a.c
    · obtain ⟨x,hx,e⟩ := s.onto (show i < s.width by omega)
      exact ⟨x, by omega, by simp only [newPos, if_pos hx, e, Price.old_of_lt h₁]⟩
    by_cases h₂ : i < s.pos a.u
    · refine ⟨s.width + (i - s.pos a.c), by omega, ?_⟩
      unfold newPos
      split <;> omega
    · obtain ⟨x,hx,e⟩ := s.onto (show i - (s.pos a.u - s.pos a.c) < s.width by omega)
      refine ⟨x, by omega, ?_⟩
      simp only [newPos, if_pos hx, e, Price.old]
      split <;> omega

def next : Batch bands m :=
  if h : s.Allowed a then s.fire a h else s

theorem next_width : s.width ≤ (s.next a).width := by
  unfold next
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_refl _

theorem pos_old (h : s.Allowed a) {x : Nat} (hx : x < s.width) :
    (s.fire a h).pos x = Price.old (s.pos a.c) (s.pos a.u) (s.pos x) := by
  simp only [fire, newPos, if_pos hx]

def read (x : Nat) : Nat :=
  if s.pos x < s.pos a.c then x else s.width + (s.pos x - s.pos a.c)

theorem read_lt {x : Nat} (h : s.Allowed a) (hx : s.Before x a.u) :
    s.read a x < (s.fire a h).width := by
  have hxu := hx.2.2
  have hxn := hx.1
  change _ < s.width + (s.pos a.u - s.pos a.c)
  unfold read
  split <;> omega

theorem pos_read {x : Nat} (h : s.Allowed a) (hx : s.Before x a.u) :
    (s.fire a h).pos (s.read a x) = s.pos x := by
  unfold read
  split
  · next hc => rw [s.pos_old a h hx.1, Price.old_of_lt hc]
  · change s.newPos a _ = _
    unfold newPos
    split <;> omega

theorem read_before {x y : Nat} (h : s.Allowed a)
    (hx : s.Before x a.u) (hy : s.Before y a.u) (hxy : s.Before x y) :
    (s.fire a h).Before (s.read a x) (s.read a y) := by
  refine ⟨s.read_lt a h hx, s.read_lt a h hy, ?_⟩
  rw [s.pos_read a h hx, s.pos_read a h hy]
  exact hxy.2.2

theorem read_below {x : Nat} (h : s.Allowed a) (hx : s.Before x a.u) :
    (s.fire a h).Before (s.read a x) a.c := by
  have hc := h.1.1
  refine ⟨s.read_lt a h hx, Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _), ?_⟩
  rw [s.pos_read a h hx, s.pos_old a h hc, Price.old_cut h.1.2.2]
  exact hx.2.2


theorem step (h : s.Allowed a) :
    Scores.Prepare bands s.width s.D (s.fire a h).width (s.fire a h).D
      (Price.old (s.pos a.c) (s.pos a.u)) :=
  .one h.1.2.2 (s.slot h.1.2.1) h.2.1 (s.paid a h)

theorem next_step : ∃ e, Scores.Prepare bands s.width s.D (s.next a).width
    (s.next a).D e ∧ ∀ x, x < s.width → (s.next a).pos x = e (s.pos x) := by
  unfold next
  split
  · next h => exact ⟨_,s.step a h,fun _ => s.pos_old a h⟩
  exact ⟨id,.refl,fun _ _ => rfl⟩

end Batch

end OneY.PairPTO.Ribbon
