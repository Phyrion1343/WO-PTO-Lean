import Std

/-!
The finite maximum-price update, §1 of the original-pair comparison.
All positions start at zero. A price of 0 means absence, and a price of
`p+1` means the physical root at position p. The new batch occupies
[c,u), so copying a root in a moved input leaves its numerical index unchanged.
-/

namespace OneY.PairPTO

abbrev Price := Nat → Nat → Nat

namespace Price

structure Valid (M : Price) (n : Nat) : Prop where
  diag : ∀ {x}, x < n → M x x = x + 1
  bound : ∀ {a b}, a < b → b < n → M a b ≤ a + 1
  same : ∀ {a b z}, a < b → b < z → z < n →
    min (M a b) (M b z) = min (M a z) (M b z)

/-- The new position of an old point. -/
def old (c u x : Nat) : Nat := if x < c then x else x + (u - c)

/-- Recode a price whose root is an old point, keeping bottom fixed. -/
def liftPrice (c u p : Nat) : Nat := if p ≤ c then p else p + (u - c)

theorem liftPrice_succ (c u p : Nat) : liftPrice c u (p + 1) = old c u p + 1 := by
  unfold liftPrice old
  split <;> split <;> omega

theorem old_strict {c u x y : Nat} (h : x < y) : old c u x < old c u y := by
  unfold old
  split <;> split <;> omega

theorem liftPrice_mono {c u x y : Nat} (h : x ≤ y) :
    liftPrice c u x ≤ liftPrice c u y := by
  unfold liftPrice
  split <;> split <;> omega

theorem liftPrice_min (c u x y : Nat) :
    min (liftPrice c u x) (liftPrice c u y) = liftPrice c u (min x y) := by
  by_cases h : x ≤ y
  · rw [Nat.min_eq_left h, Nat.min_eq_left (liftPrice_mono h)]
  · have h' : y ≤ x := by omega
    rw [Nat.min_eq_right h', Nat.min_eq_right (liftPrice_mono h')]

private theorem min_liftPrice {c u x : Nat} (hx : x ≤ c) (p : Nat) :
    min x (liftPrice c u p) = min x p := by
  unfold liftPrice
  split <;> omega

/-- The caller uses u below the paying layer, θ on it, and zero above it. -/
def seam (M : Price) (c u cap x y : Nat) : Nat :=
  min (min cap (M x u)) (liftPrice c u (M c y))

/-- Total function whose intended domain is x ≤ y < n + (u − c). -/
def copy (M : Price) (c u cap : Nat) : Price := fun x y =>
  if y < u then M x y
  else if x < c then M x (y - (u - c))
  else if x < u then seam M c u cap x (y - (u - c))
  else liftPrice c u (M (x - (u - c)) (y - (u - c)))

variable {M : Price} {n c u cap : Nat}

theorem Valid.bound_le (h : Valid M n) {a b : Nat} (hab : a ≤ b) (hb : b < n) :
    M a b ≤ a + 1 := by
  rcases Nat.eq_or_lt_of_le hab with e | l
  · subst b
    rw [h.diag hb]
    exact Nat.le_refl _
  · exact h.bound l hb

theorem Valid.same_le (h : Valid M n) {a b z : Nat} (hab : a ≤ b) (hbz : b ≤ z)
    (hz : z < n) : min (M a b) (M b z) = min (M a z) (M b z) := by
  rcases Nat.eq_or_lt_of_le hab with e | l
  · subst b
    rw [h.diag (Nat.lt_of_le_of_lt hbz hz), Nat.min_eq_right (h.bound_le hbz hz),
      Nat.min_self]
  rcases Nat.eq_or_lt_of_le hbz with e | l'
  · subst z
    rfl
  · exact h.same l l' hz

private theorem restrict_min {a b d w : Nat} (h : min a d = min b d) (hw : w ≤ d) :
    min a w = min b w := by omega

private theorem Valid.same_before (h : Valid M n) {x y z : Nat}
    (hx : x < c) (hy : c ≤ y) (hyu : y < u) (hun : u < n)
    (hz : c ≤ z) (hzn : z < n) (hpay : min cap (c+1) ≤ M c u) :
    min (M x y) (seam M c u cap y z) = min (M x z) (seam M c u cap y z) := by
  let w := min c (seam M c u cap y z)
  have hxy : x < y := by omega
  have hcu : c < u := by omega
  have hxz : x < z := by omega
  have hwy : w ≤ M y u := by unfold w seam; omega
  have hwc : w ≤ M c u := by unfold w seam; omega
  have hwz : w ≤ M c z := by
    unfold w seam liftPrice
    split <;> omega
  have h₁ := restrict_min (h.same hxy hyu hun) hwy
  have h₂ := restrict_min (h.same hx hcu hun) hwc
  have h₃ := restrict_min (h.same_le (Nat.le_of_lt hx) hz hzn) hwz
  have bx := h.bound hxy (Nat.lt_trans hyu hun)
  have bz := h.bound hxz hzn
  have ha : min (M x y) w = min (M x z) w := h₁.trans (h₂.symm.trans h₃)
  unfold w at ha
  omega

private theorem Valid.same_inside (h : Valid M n) {x y z : Nat}
    (hxy : x < y) (hyu : y < u) (hun : u < n) :
    min (M x y) (seam M c u cap y z) =
      min (seam M c u cap x z) (seam M c u cap y z) := by
  have e := h.same hxy hyu hun
  unfold seam
  omega

private theorem Valid.same_after (h : Valid M n) {x y z : Nat}
    (hcy : c ≤ y) (hyz : y < z) (hzn : z < n) :
    min (seam M c u cap x y) (liftPrice c u (M y z)) =
      min (seam M c u cap x z) (liftPrice c u (M y z)) := by
  have he : min (liftPrice c u (M c y)) (liftPrice c u (M y z)) =
      min (liftPrice c u (M c z)) (liftPrice c u (M y z)) := by
    rw [liftPrice_min, liftPrice_min, h.same_le hcy (Nat.le_of_lt hyz) hzn]
  unfold seam
  omega

theorem Valid.copy (h : Valid M n) (hcu : c < u) (hun : u < n)
    (hpay : min cap (c+1) ≤ M c u) :
    Valid (Price.copy M c u cap) (n + (u - c)) where
  diag := by
    intro x hx
    by_cases hxu : x < u
    · simpa only [Price.copy, if_pos hxu] using h.diag (Nat.lt_trans hxu hun)
    have hxc : ¬ x < c := by omega
    have hb : x - (u - c) < n := by omega
    simp only [Price.copy, if_neg hxu, if_neg hxc, h.diag hb, liftPrice_succ, old]
    split <;> omega
  bound := by
    intro x y hxy hy
    by_cases hyu : y < u
    · simpa only [Price.copy, if_pos hyu] using h.bound hxy (Nat.lt_trans hyu hun)
    have hy' : y - (u - c) < n := by omega
    simp only [Price.copy, if_neg hyu]
    split
    · exact h.bound (by omega) hy'
    split
    · have h1 := h.bound (a := x) (by omega) hun
      unfold seam
      omega
    · have h1 := h.bound (a := x - (u - c)) (by omega) hy'
      unfold liftPrice
      split <;> omega
  same := by
    intro x y z hxy hyz hz
    by_cases hzu : z < u
    · have hyu : y < u := by omega
      simpa only [Price.copy, if_pos hzu, if_pos hyu] using
        h.same hxy hyz (Nat.lt_trans hzu hun)
    have hz' : z - (u - c) < n := by omega
    have hcz : c ≤ z - (u - c) := by omega
    by_cases hyu : y < u
    · by_cases hyc : y < c
      · have hxc : x < c := by omega
        simpa only [Price.copy, if_pos hyu, if_neg hzu, if_pos hxc, if_pos hyc] using
          h.same hxy (by omega) hz'
      by_cases hxc : x < c
      · simp only [Price.copy, if_pos hyu, if_neg hzu, if_pos hxc, if_neg hyc]
        exact h.same_before hxc (by omega) hyu hun hcz hz' hpay
      · simp only [Price.copy, if_pos hyu, if_neg hzu, if_neg hxc, if_neg hyc,
          if_pos (show x < u by omega)]
        exact h.same_inside hxy hyu hun
    have hyc : ¬ y < c := by omega
    have hcy : c ≤ y - (u - c) := by omega
    have hyz' : y - (u - c) < z - (u - c) := by omega
    simp only [Price.copy, if_neg hzu, if_neg hyu, if_neg hyc]
    by_cases hxc : x < c
    · have hx' : x < y - (u - c) := by omega
      have b₁ := h.bound hx' (Nat.lt_trans hyz' hz')
      have b₂ := h.bound (Nat.lt_trans hx' hyz') hz'
      simp only [if_pos hxc]
      rw [min_liftPrice (by omega : M x (y - (u - c)) ≤ c),
        min_liftPrice (by omega : M x (z - (u - c)) ≤ c)]
      exact h.same hx' hyz' hz'
    by_cases hxu : x < u
    · simp only [if_neg hxc, if_pos hxu]
      exact h.same_after hcy hyz' hz'
    · simp only [if_neg hxc, if_neg hxu]
      rw [liftPrice_min, liftPrice_min, h.same (by omega) hyz' hz']

theorem old_of_lt {x : Nat} (hx : x < c) : old c u x = x := by
  simp only [old, if_pos hx]

theorem old_of_ge {x : Nat} (hx : c ≤ x) : old c u x = x + (u - c) := by
  simp only [old, if_neg (Nat.not_lt.mpr hx)]

theorem old_cut (hcu : c < u) : old c u c = u := by
  rw [old_of_ge (Nat.le_refl _)]
  omega

theorem old_lt {x : Nat} (hx : x < n) : old c u x < n + (u - c) := by
  unfold old
  split <;> omega

/-- A complete input keeps the price of every internal edge. -/
theorem copy_internal {x y : Nat} (hy : y < u) :
    copy M c u cap x y = M x y := by
  simp only [copy, if_pos hy]

/-- The price of an old pair is unchanged as a physical root. -/
theorem Valid.copy_old (h : Valid M n) (hcu : c < u)
    {x y : Nat} (hxy : x ≤ y) (hy : y < n) :
    Price.copy M c u cap (old c u x) (old c u y) = liftPrice c u (M x y) := by
  by_cases hxc : x < c
  · rw [old_of_lt hxc]
    have e : liftPrice c u (M x y) = M x y := by
      have h1 := h.bound_le hxy hy
      simp only [liftPrice, if_pos (show M x y ≤ c by omega)]
    rw [e]
    by_cases hyc : y < c
    · rw [old_of_lt hyc, copy_internal (Nat.lt_trans hyc hcu)]
    · rw [old_of_ge (by omega : c ≤ y)]
      simp only [Price.copy, if_neg (show ¬ y + (u - c) < u by omega), if_pos hxc,
        Nat.add_sub_cancel]
  · rw [old_of_ge (by omega : c ≤ x), old_of_ge (by omega : c ≤ y)]
    simp only [Price.copy, if_neg (show ¬ y + (u - c) < u by omega),
      if_neg (show ¬ x + (u - c) < c by omega),
      if_neg (show ¬ x + (u - c) < u by omega), Nat.add_sub_cancel]

theorem Valid.preserve (h : Valid M n) (hcu : c < u)
    {x y p : Nat} (hxy : x ≤ y) (hy : y < n) (hp : p + 1 ≤ M x y) :
    old c u p + 1 ≤ Price.copy M c u cap (old c u x) (old c u y) := by
  rw [h.copy_old hcu hxy hy, ← liftPrice_succ]
  exact liftPrice_mono hp

/-- The old cut has new position u. A copied sender returns exactly
its old endpoint price truncated to the allowed cutoff. -/
theorem Valid.copy_to_cut (h : Valid M n) (hcu : c < u) (hun : u < n)
    {x : Nat} (hcx : c ≤ x) (hxu : x < u) :
    Price.copy M c u cap x (old c u c) = min cap (M x u) := by
  have bx := h.bound hxu hun
  rw [old_cut hcu]
  simp only [Price.copy, if_neg (Nat.lt_irrefl u), if_neg (Nat.not_lt.mpr hcx), if_pos hxu,
    seam, show u - (u - c) = c by omega, h.diag (Nat.lt_trans hcu hun),
    liftPrice_succ, old_cut hcu]
  omega

/-- All requested endpoint facts survive, even when the sender is frozen.
In the latter case the same-target identity supplies the old edge to c. -/
theorem Valid.template (h : Valid M n) (hcu : c < u) (hun : u < n)
    (hpay : min cap (c+1) ≤ M c u) {x p : Nat} (hxu : x < u)
    (hp : p + 1 ≤ M x u) (ht : p + 1 ≤ cap) :
    p + 1 ≤ Price.copy M c u cap x (old c u c) := by
  by_cases hxc : x < c
  · have e := h.same hxc hcu hun
    have b := h.bound hxu hun
    have ho := h.copy_old (cap := cap) hcu (Nat.le_of_lt hxc) (Nat.lt_trans hcu hun)
    rw [old_of_lt hxc] at ho
    rw [ho]
    unfold liftPrice
    split <;> omega
  · rw [h.copy_to_cut hcu hun (by omega) hxu]
    omega

end Price

/-- Layer numbers and physical point names are both zero-based. -/
abbrev Prices := Nat → Price

namespace Prices

structure Valid (M : Prices) (r n : Nat) : Prop where
  layer : ∀ {i}, i < r → Price.Valid (M i) n
  lower : ∀ {i j x y}, i < j → j < r → x < y → y < n →
    0 < M j x y → M i x y = x + 1

def cap (k θ u i : Nat) : Nat := if i < k then u else if i = k then θ else 0

def copy (M : Prices) (c u k θ : Nat) : Prices :=
  fun i => Price.copy (M i) c u (cap k θ u i)

variable {M : Prices} {r n c u k θ : Nat}

theorem Valid.lower_le (h : Valid M r n) {i j x y : Nat} (hij : i < j) (hjr : j < r)
    (hxy : x ≤ y) (hy : y < n) (hne : 0 < M j x y) : M i x y = x + 1 := by
  rcases Nat.eq_or_lt_of_le hxy with e | l
  · subst y
    exact (h.layer (Nat.lt_trans hij hjr)).diag hy
  · exact h.lower hij hjr l hy hne

theorem Valid.cutoff (h : Valid M r n) (hcu : c < u) (hun : u < n)
    (hkr : k < r) (hpay : θ + 1 ≤ M k c u) (i : Nat) :
    min (cap k θ u i) (c + 1) ≤ M i c u := by
  unfold cap
  split
  · next hik =>
      rw [h.lower hik hkr hcu hun (by omega)]
      omega
  split
  · next he =>
      subst i
      omega
  · omega

theorem Valid.copy (h : Valid M r n) (hcu : c < u) (hun : u < n)
    (hkr : k < r) (hpay : θ + 1 ≤ M k c u) :
    Valid (Prices.copy M c u k θ) r (n + (u - c)) where
  layer := by
    intro i hi
    exact (h.layer hi).copy hcu hun (h.cutoff hcu hun hkr hpay i)
  lower := by
    intro i j x y hij hjr hxy hy hne
    by_cases hyu : y < u
    · simp only [Prices.copy, Price.copy_internal hyu] at hne ⊢
      exact h.lower hij hjr hxy (Nat.lt_trans hyu hun) hne
    have hy' : y - (u - c) < n := by omega
    have hcy : c ≤ y - (u - c) := by omega
    simp only [Prices.copy, Price.copy, if_neg hyu] at hne ⊢
    by_cases hxc : x < c
    · simp only [if_pos hxc] at hne ⊢
      exact h.lower hij hjr (by omega) hy' hne
    simp only [if_neg hxc] at hne ⊢
    by_cases hxu : x < u
    · simp only [if_pos hxu, Price.seam] at hne ⊢
      have hc : 0 < cap k θ u j := by omega
      have hik : i < k := by
        unfold cap at hc
        split at hc
        · omega
        split at hc <;> omega
      have hpos : 0 < M j c (y - (u-c)) := by
        unfold Price.liftPrice at hne
        split at hne <;> omega
      rw [h.lower hij hjr hxu hun (by omega), h.lower_le hij hjr hcy hy' hpos,
        Price.liftPrice_succ, Price.old_cut hcu]
      simp only [cap, if_pos hik]
      omega
    · simp only [if_neg hxu] at hne ⊢
      have hpos : 0 < M j (x - (u-c)) (y - (u-c)) := by
        unfold Price.liftPrice at hne
        split at hne <;> omega
      rw [h.lower hij hjr (by omega) hy' hpos, Price.liftPrice_succ,
        Price.old_of_ge (by omega : c ≤ x - (u-c))]
      omega

theorem Valid.template (h : Valid M r n) (hcu : c < u) (hun : u < n)
    (hkr : k < r) (hpay : θ + 1 ≤ M k c u) {i x p : Nat} (hxu : x < u)
    (hp : p + 1 ≤ M i x u) (ht : i < k ∨ (i = k ∧ p < θ)) :
    p + 1 ≤ Prices.copy M c u k θ i x (Price.old c u c) := by
  have hi : i < r := by omega
  apply (h.layer hi).template hcu hun (h.cutoff hcu hun hkr hpay i) hxu hp
  have bx := (h.layer hi).bound hxu hun
  unfold cap
  split
  · omega
  split <;> omega

/-- The two-point initial seed and all finite complete initial cliques. -/
def full : Prices := fun _ x _ => x + 1

theorem full_valid (r n : Nat) : Valid full r n where
  layer := by
    intro i hi
    constructor
    · intros; rfl
    · intros; exact Nat.le_refl _
    · intros; rfl
  lower := by intros; rfl

end Prices
end OneY.PairPTO
