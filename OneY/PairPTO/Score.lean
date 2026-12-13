import OneY.PairPTO.Threshold

/-!
# Geometric scores and the update (R)

Scores store zero for absence and `j + 1` for a highest row `j`. The
diagonal is the encoded height. The layer and payment row are zero based.
Only the upper triangle of each finite table is constrained.
-/

namespace OneY.PairPTO

abbrev Score := Nat → Nat → Nat
abbrev Scores := Nat → Score

namespace Score

open Price (old old_of_lt old_of_ge old_lt old_cut old_strict)

def row (D : Score) (x : Nat) : Nat := D x x - 1

structure Full (D : Score) (n x y : Nat) : Prop where
  le : x ≤ y
  valid : y < n
  score : D x y = D x x

structure Valid (D : Score) (n : Nat) : Prop where
  diag : ∀ {x}, x < n → 0 < D x x
  bound : ∀ {x y}, x < y → y < n → D x y ≤ D x x
  strict : ∀ {x y}, x < y → y < n → D x y < D y y
  same : ∀ {x y z}, x < y → y < z → z < n →
    min (D x y) (D y z) = min (D x z) (D y z)

variable {D : Score} {n a b c d u k j i x y z : Nat}

theorem Valid.row (h : Valid D n) (hx : x < n) : Score.row D x + 1 = D x x := by
  have := h.diag hx
  unfold Score.row
  omega

theorem Valid.bound_le (h : Valid D n) (hxy : x ≤ y) (hy : y < n) : D x y ≤ D x x := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · exact Nat.le_refl _
  · exact h.bound lt hy

theorem Valid.same_le (h : Valid D n) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z < n) :
    min (D x y) (D y z) = min (D x z) (D y z) := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · have := h.bound_le hyz hz
    omega
  rcases Nat.eq_or_lt_of_le hyz with rfl | lt'
  · rfl
  · exact h.same lt lt' hz

theorem Full.refl (hx : x < n) : Full D n x x := ⟨Nat.le_refl _, hx, rfl⟩

theorem Full.trans (f : Full D n x y) (g : Full D n y z) (h : Valid D n) :
    Full D n x z := by
  have xz := Nat.le_trans f.le g.le
  refine ⟨xz, g.valid, ?_⟩
  have := h.same_le f.le g.le g.valid
  have := h.bound_le xz g.valid
  have xy := f.score
  have yz := g.score
  rcases Nat.eq_or_lt_of_le f.le with rfl | lt
  · exact yz
  · have := h.strict lt f.valid
    omega

theorem Valid.strict_rows (h : Valid D n) (f : Full D n x z) (g : Full D n y z)
    (hxy : x < y) : Score.row D x < Score.row D y := by
  have hy := Nat.lt_of_le_of_lt g.le g.valid
  have := h.same_le (Nat.le_of_lt hxy) g.le g.valid
  have := h.strict hxy hy
  have := h.diag (Nat.lt_trans hxy hy)
  have := f.score
  have := g.score
  unfold Score.row
  omega

/-- The old branch which acquires additional rows at a lower layer. -/
def branch (D : Score) (c k i x : Nat) : Prop :=
  i < k ∧ c ≤ x ∧ D c c ≤ D c x

instance (D : Score) (c k i x : Nat) : Decidable (branch D c k i x) := by
  unfold branch
  infer_instance

/-- D-bar, in the *old* coordinates. -/
def updated (D : Score) (c u k i : Nat) : Score := fun x y =>
  if branch D c k i x ∧ D c c ≤ D x y then D x y + (D u u - D c c) else D x y

theorem updated_ge : D x y ≤ updated D c u k i x y := by
  unfold updated
  split <;> omega

theorem updated_frozen (hx : x < c) : updated D c u k i x y = D x y := by
  simp [updated, branch, Nat.not_le_of_lt hx]

theorem updated_above (hi : k ≤ i) : updated D c u k i x y = D x y := by
  simp [updated, branch, Nat.not_lt_of_ge hi]

theorem Valid.updated_pos (h : Valid D n) (hc : c < n) :
    0 < updated D c u k i x y ↔ 0 < D x y := by
  have := h.diag hc
  unfold updated
  split <;> omega

/-- At the old height of c a true edge cannot cross the boundary of its
full subtree. In particular its sender cannot be a frozen point. -/
theorem Valid.branch_iff (h : Valid D n) (hxy : x ≤ y) (hy : y < n)
    (edge : D c c ≤ D x y) : branch D c k i x ↔ branch D c k i y := by
  constructor
  · rintro ⟨lt, cx, f⟩
    have := h.same_le cx hxy hy
    exact ⟨lt, Nat.le_trans cx hxy, by omega⟩
  · rintro ⟨lt, cy, f⟩
    rcases Nat.lt_or_ge x c with xc | cx
    · have := h.same_le (Nat.le_of_lt xc) cy hy
      have := h.strict xc (Nat.lt_of_le_of_lt cy hy)
      omega
    · have := h.same_le cx hxy hy
      exact ⟨lt, cx, by omega⟩

theorem Valid.updated (h : Valid D n) : Valid (Score.updated D c u k i) n where
  diag := fun hx => Nat.lt_of_lt_of_le (h.diag hx) updated_ge
  bound := by
    intro x y hxy hy
    have := h.bound hxy hy
    unfold Score.updated
    by_cases br : branch D c k i x
    · simp only [br, true_and]
      split <;> split <;> omega
    · simp [br, this]
  strict := by
    intro x y hxy hy
    have st := h.strict hxy hy
    have iff := fun e => h.branch_iff (k := k) (i := i) (c := c) (Nat.le_of_lt hxy) hy e
    unfold Score.updated
    split
    · next g =>
      rw [if_pos (And.intro ((iff g.2).mp g.1) (Nat.le_trans g.2 (Nat.le_of_lt st)))]
      omega
    · split <;> omega
  same := by
    intro x y z hxy hyz hz
    have same := h.same hxy hyz hz
    by_cases high : D c c ≤ D x y
    · have iff := h.branch_iff (k := k) (i := i) (Nat.le_of_lt hxy) (Nat.lt_trans hyz hz) high
      unfold Score.updated
      by_cases br : branch D c k i y
      · simp only [iff, br, true_and, if_pos high]
        split <;> split <;> omega
      · simp [iff, br, same]
    · unfold Score.updated
      rw [if_neg (fun t => high t.2)]
      split <;> split <;> omega

/-- Reading a row by its full-ancestor root is stable even when the
integer row number changes. No assumption on a→y is needed. -/
theorem Valid.updated_read (h : Valid D n) (f : Full D n a x)
    (val : D a a ≤ D x y) :
    Score.updated D c u k i a a ≤ Score.updated D c u k i x y := by
  unfold Score.updated
  split
  · next g =>
    have high := g.2
    have br := (h.branch_iff (k := k) (i := i) f.le f.valid
      (Nat.le_trans high (Nat.le_of_eq f.score.symm))).mp g.1
    rw [if_pos (And.intro br (Nat.le_trans high val))]
    omega
  · split <;> omega

theorem updated_full (f : Full D n x y) : Full (updated D c u k i) n x y := by
  refine ⟨f.le, f.valid, ?_⟩
  unfold updated
  rw [f.score]

/-- Lower layers have no effective cap, since D(x,u) is below D(u,u).
The payment layer is capped by the encoded predecessor of the payment
row, and all higher layers have no cross-seam edge. -/
def cap (D : Score) (u k j i : Nat) : Nat :=
  if i < k then D u u else if i = k then j else 0

def seam (D : Score) (c u k j i x y : Nat) : Nat :=
  min (min (cap D u k j i) (D x u)) (updated D c u k i c y)

def copy (D : Score) (c u k j i : Nat) : Score := fun x y =>
  if y < u then D x y
  else if x < c then D x (y - (u - c))
  else if x < u then seam D c u k j i x (y - (u - c))
  else updated D c u k i (x - (u - c)) (y - (u - c))

theorem copy_internal (hy : y < u) : copy D c u k j i x y = D x y := by
  simp only [copy, if_pos hy]

theorem copy_old (hcu : c < u) (hxy : x ≤ y) :
    copy D c u k j i (old c u x) (old c u y) = updated D c u k i x y := by
  by_cases hx : x < c
  · rw [old_of_lt hx, updated_frozen hx]
    by_cases hy : y < c
    · rw [old_of_lt hy, copy_internal (Nat.lt_trans hy hcu)]
    · rw [old_of_ge (by omega : c ≤ y)]
      simp only [copy, if_neg (show ¬ y + (u - c) < u by omega), if_pos hx, Nat.add_sub_cancel]
  · rw [old_of_ge (by omega : c ≤ x), old_of_ge (by omega : c ≤ y)]
    simp only [copy, if_neg (show ¬ y + (u - c) < u by omega),
      if_neg (show ¬ x + (u - c) < c by omega),
      if_neg (show ¬ x + (u - c) < u by omega), Nat.add_sub_cancel]

theorem copy_cross (hcu : c < u) (hcx : c ≤ x) (hxu : x < u) (hcy : c ≤ y) :
    copy D c u k j i x (old c u y) = seam D c u k j i x y := by
  rw [old_of_ge hcy]
  simp only [copy, if_neg (show ¬ y + (u - c) < u by omega), if_neg (Nat.not_lt.mpr hcx),
    if_pos hxu, Nat.add_sub_cancel]

theorem Full.copy_old (f : Full D n x y) (hcu : c < u) :
    Full (copy D c u k j i) (n + (u - c)) (old c u x) (old c u y) := by
  have le : old c u x ≤ old c u y := by
    rcases Nat.eq_or_lt_of_le f.le with rfl | lt
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (old_strict lt)
  refine ⟨le, old_lt f.valid, ?_⟩
  rw [Score.copy_old hcu f.le, Score.copy_old hcu (Nat.le_refl _)]
  exact (updated_full f).score

theorem Valid.copy_read (h : Valid D n) (hcu : c < u) (hxy : x ≤ y)
    (f : Full D n a x) (val : D a a ≤ D x y) :
    copy D c u k j i (old c u a) (old c u a) ≤ copy D c u k j i (old c u x) (old c u y) := by
  rw [copy_old hcu (Nat.le_refl _), copy_old hcu hxy]
  exact h.updated_read f val

/-- A legal preparation at this layer. Lower levels must be full from
c to u. On all other levels the cap is supported by c→u. -/
def Allowed (D : Score) (c u k j i : Nat) : Prop :=
  (i < k → D c u = D c c) ∧ (i = k → j + 1 ≤ D c u)

theorem Valid.updated_cut (h : Valid D n) (hcu : c < u) (hu : u < n)
    (lo : i < k) (full : D c u = D c c) : Score.updated D c u k i c c = D u u := by
  have := h.strict hcu hu
  simp only [Score.updated, branch, lo, Nat.le_refl, and_self, ↓reduceIte]
  omega

theorem Valid.return_lt (h : Valid D n) (hcu : c < u) (hu : u < n)
    (ok : Allowed D c u k j i) (hxu : x < u) :
    min (cap D u k j i) (D x u) < Score.updated D c u k i c c := by
  by_cases lo : i < k
  · rw [h.updated_cut hcu hu lo (ok.1 lo)]
    have := h.strict hxu hu
    omega
  rw [updated_above (Nat.le_of_not_gt lo)]
  have := h.diag (Nat.lt_trans hcu hu)
  have := h.bound hcu hu
  unfold cap
  rw [if_neg lo]
  split
  · next eq => have := ok.2 eq; omega
  · omega

private theorem Valid.same_before (h : Valid D n) (hx : x < c) (hcy : c ≤ y)
    (hyu : y < u) (hu : u < n) (hcz : c ≤ z) (hz : z < n)
    (ok : Allowed D c u k j i) :
    min (D x y) (seam D c u k j i y z) = min (D x z) (seam D c u k j i y z) := by
  have hcu := Nat.lt_of_le_of_lt hcy hyu
  have st := h.strict hx (Nat.lt_trans hcu hu)
  let w := seam D c u k j i y z
  have w₁ : w ≤ D y u := by unfold w seam; omega
  have w₂ : w ≤ D c u ∨ D x c < D c u := by
    by_cases lo : i < k
    · exact Or.inr (by rw [ok.1 lo]; exact st)
    left
    unfold w seam cap
    rw [if_neg lo]
    split
    · next eq => have := ok.2 eq; omega
    · omega
  have w₃ : w ≤ D c z ∨ D x c < D c z := by
    unfold w seam Score.updated
    split <;> omega
  have a : min (D x y) w = min (D x u) w := by
    have := h.same (Nat.lt_of_lt_of_le hx hcy) hyu hu
    omega
  have b : min (D x u) w = min (D x c) w := by
    have := h.same hx hcu hu
    omega
  have d : min (D x c) w = min (D x z) w := by
    have := h.same_le (Nat.le_of_lt hx) hcz hz
    omega
  exact a.trans (b.trans d)

private theorem Valid.same_inside (h : Valid D n) (hxy : x < y) (hyu : y < u) (hu : u < n) :
    min (D x y) (seam D c u k j i y z) =
      min (seam D c u k j i x z) (seam D c u k j i y z) := by
  have e := h.same hxy hyu hu
  unfold seam
  omega

private theorem Valid.same_after (h : Valid D n) (hcy : c ≤ y) (hyz : y < z) (hz : z < n) :
    min (seam D c u k j i x y) (Score.updated D c u k i y z) =
      min (seam D c u k j i x z) (Score.updated D c u k i y z) := by
  have e := (h.updated (c := c) (u := u) (k := k) (i := i)).same_le hcy (Nat.le_of_lt hyz) hz
  unfold seam
  omega

theorem Valid.copy (h : Valid D n) (hcu : c < u) (hu : u < n) (ok : Allowed D c u k j i) :
    Valid (Score.copy D c u k j i) (n + (u - c)) where
  diag := by
    intro x hx
    by_cases hxu : x < u
    · rw [copy_internal hxu]
      exact h.diag (Nat.lt_trans hxu hu)
    have hx' : x - (u - c) < n := by omega
    simp only [Score.copy, if_neg hxu, if_neg (show ¬ x < c by omega)]
    exact h.updated.diag hx'
  bound := by
    intro x y hxy hy
    by_cases hyu : y < u
    · rw [copy_internal hyu, copy_internal (Nat.lt_trans hxy hyu)]
      exact h.bound hxy (Nat.lt_trans hyu hu)
    have hy' : y - (u - c) < n := by omega
    simp only [Score.copy, if_neg hyu]
    by_cases hxc : x < c
    · rw [if_pos hxc, if_pos (Nat.lt_trans hxc hcu)]
      exact h.bound (by omega) hy'
    simp only [if_neg hxc]
    by_cases hxu : x < u
    · simp only [if_pos hxu, seam]
      have := h.bound hxu hu
      omega
    simp only [if_neg hxu]
    exact h.updated.bound (by omega) hy'
  strict := by
    intro x y hxy hy
    by_cases hyu : y < u
    · rw [copy_internal hyu, copy_internal hyu]
      exact h.strict hxy (Nat.lt_trans hyu hu)
    have hy' : y - (u - c) < n := by omega
    have cy : c ≤ y - (u - c) := by omega
    simp only [Score.copy, if_neg hyu, if_neg (show ¬ y < c by omega)]
    by_cases hxc : x < c
    · rw [if_pos hxc]
      exact Nat.lt_of_lt_of_le (h.strict (by omega) hy') updated_ge
    simp only [if_neg hxc]
    by_cases hxu : x < u
    · simp only [if_pos hxu, seam]
      rcases Nat.eq_or_lt_of_le cy with eq | lt
      · rw [← eq]
        exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (h.return_lt hcu hu ok hxu)
      · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (h.updated.strict lt hy')
    simp only [if_neg hxu]
    exact h.updated.strict (by omega) hy'
  same := by
    intro x y z hxy hyz hz
    by_cases hzu : z < u
    · simp only [copy_internal hzu, copy_internal (Nat.lt_trans hyz hzu)]
      exact h.same hxy hyz (Nat.lt_trans hzu hu)
    have hz' : z - (u - c) < n := by omega
    have cz : c ≤ z - (u - c) := by omega
    by_cases hyu : y < u
    · by_cases hyc : y < c
      · have hxc : x < c := by omega
        simp only [Score.copy, if_pos hyu, if_neg hzu, if_pos hxc, if_pos hyc]
        exact h.same hxy (by omega) hz'
      by_cases hxc : x < c
      · simp only [Score.copy, if_pos hyu, if_neg hzu, if_pos hxc, if_neg hyc]
        exact h.same_before hxc (by omega) hyu hu cz hz' ok
      · simp only [Score.copy, if_pos hyu, if_neg hzu, if_neg hxc, if_neg hyc,
          if_pos (show x < u by omega)]
        exact h.same_inside hxy hyu hu
    have hyc : ¬ y < c := by omega
    have cy : c ≤ y - (u - c) := by omega
    have yz : y - (u - c) < z - (u - c) := by omega
    simp only [Score.copy, if_neg hzu, if_neg hyu, if_neg hyc]
    by_cases hxc : x < c
    · simp only [if_pos hxc]
      have e := (h.updated (c := c) (u := u) (k := k) (i := i)).same
        (Nat.lt_of_lt_of_le hxc cy) yz hz'
      rw [updated_frozen hxc, updated_frozen hxc] at e
      exact e
    simp only [if_neg hxc]
    by_cases hxu : x < u
    · simp only [if_pos hxu]
      exact h.same_after cy yz hz'
    · simp only [if_neg hxu]
      exact h.updated.same (by omega) yz hz'

theorem copy_pay (hcu : c < u) (hcx : c ≤ x) (hxu : x < u) (hcy : c ≤ y) :
    copy D c u k j k x (old c u y) = min (min j (D x u)) (D c y) := by
  simp only [copy_cross hcu hcx hxu hcy, seam, cap, Nat.lt_irrefl, ↓reduceIte,
    updated_above (Nat.le_refl k)]

theorem copy_above (hcu : c < u) (hcx : c ≤ x) (hxu : x < u) (hcy : c ≤ y) (hi : k < i) :
    copy D c u k j i x (old c u y) = 0 := by
  simp [copy_cross hcu hcx hxu hcy, seam, cap, Nat.not_lt_of_ge (Nat.le_of_lt hi),
    (Nat.ne_of_lt hi).symm]

theorem Valid.copy_below (h : Valid D n) (hcu : c < u) (hu : u < n)
    (hcx : c ≤ x) (hxu : x < u) (hcy : c ≤ y) (hi : i < k) :
    Score.copy D c u k j i x (old c u y) = min (D x u) (Score.updated D c u k i c y) := by
  rw [copy_cross hcu hcx hxu hcy]
  simp only [seam, cap, if_pos hi, Nat.min_eq_right (Nat.le_of_lt (h.strict hxu hu))]

theorem Valid.copy_full_below (h : Valid D n) (hcu : c < u) (hu : u < n)
    (hcx : c ≤ x) (hxu : x < u) (hi : i < k)
    (cu : D c u = D c c) (xu : D x u = D x x) (cy : Full D n c y) :
    Full (Score.copy D c u k j i) (n + (u - c)) x (old c u y) := by
  have xy : x ≤ old c u y := by rw [old_of_ge cy.le]; have := cy.le; omega
  refine ⟨xy, old_lt cy.valid, ?_⟩
  rw [h.copy_below hcu hu hcx hxu cy.le hi, (updated_full cy).score,
    h.updated_cut hcu hu hi cu, copy_internal hxu, Nat.min_eq_left (Nat.le_of_lt (h.strict hxu hu))]
  exact xu

end Score

namespace Scores

open Price (old old_of_lt old_of_ge old_lt old_cut old_strict)
open Score (Full copy_internal copy_old updated_frozen updated_full)

structure Valid (D : Scores) (s n : Nat) : Prop where
  layer : ∀ {i}, i < s → Score.Valid (D i) n
  lower : ∀ {i l x y}, i < l → l < s → x < y → y < n →
    0 < D l x y → D i x y = D i x x

def copy (D : Scores) (c u k j : Nat) : Scores :=
  fun i => Score.copy (D i) c u k j i

variable {D : Scores} {s n a c u k j i l x y z : Nat}

theorem Valid.allowed (h : Valid D s n) (hcu : c < u) (hu : u < n)
    (hk : k < s) (pay : j + 1 ≤ D k c u) (i : Nat) : Score.Allowed (D i) c u k j i :=
  ⟨fun lo => h.lower lo hk hcu hu (by omega), fun e => e.symm ▸ pay⟩

theorem Valid.lower_le (h : Valid D s n) (hil : i < l) (hl : l < s)
    (hxy : x ≤ y) (hy : y < n) (pos : 0 < D l x y) : Full (D i) n x y := by
  rcases Nat.eq_or_lt_of_le hxy with rfl | lt
  · exact .refl hy
  · exact ⟨hxy, hy, h.lower hil hl lt hy pos⟩

theorem Valid.copy (h : Valid D s n) (hcu : c < u) (hu : u < n)
    (hk : k < s) (pay : j + 1 ≤ D k c u) :
    Valid (Scores.copy D c u k j) s (n + (u - c)) where
  layer := fun hi => (h.layer hi).copy hcu hu (h.allowed hcu hu hk pay _)
  lower := by
    intro i l x y hil hl hxy hy pos
    by_cases hyu : y < u
    · simp only [Scores.copy, copy_internal hyu,
        copy_internal (Nat.lt_trans hxy hyu)] at pos ⊢
      exact h.lower hil hl hxy (Nat.lt_trans hyu hu) pos
    have cy : c ≤ y - (u - c) := by omega
    have hy' : y - (u - c) < n := by omega
    have eq : y = old c u (y - (u - c)) := by rw [old_of_ge cy]; omega
    have posUp (a : Nat) := (h.layer hl).updated_pos (k := k) (u := u) (i := l) (x := a) (y := y - (u-c))
      (Nat.lt_trans hcu hu)
    by_cases hxc : x < c
    · simp only [Scores.copy, Score.copy, if_neg hyu, if_pos hxc,
        if_pos (Nat.lt_trans hxc hcu)] at pos ⊢
      exact h.lower hil hl (Nat.lt_of_lt_of_le hxc cy) hy' pos
    by_cases hxu : x < u
    · unfold Scores.copy at pos ⊢
      rw [eq, Score.copy_cross hcu (by omega) hxu cy] at pos
      unfold Score.seam at pos
      have cap_pos : 0 < Score.cap (D l) u k j l := by omega
      have lo : i < k := by
        unfold Score.cap at cap_pos
        split at cap_pos
        · omega
        split at cap_pos <;> omega
      have pc : 0 < D l c (y - (u - c)) := (posUp c).mp (by omega)
      have xu := h.lower hil hl hxu hu (by omega)
      have cu := h.lower lo hk hcu hu (by omega)
      have cy' := h.lower_le hil hl cy hy' pc
      rw [eq]
      exact ((h.layer (Nat.lt_trans hil hl)).copy_full_below hcu hu (by omega)
        hxu lo cu xu cy').score
    · have cx : c ≤ x - (u - c) := by omega
      have xy : x - (u - c) < y - (u - c) := by omega
      have eqx : x = old c u (x - (u - c)) := by rw [old_of_ge cx]; omega
      unfold Scores.copy at pos ⊢
      rw [eqx, eq, copy_old hcu (Nat.le_of_lt xy)] at pos
      rw [eqx, eq, copy_old hcu (Nat.le_of_lt xy), copy_old hcu (Nat.le_refl _)]
      exact (updated_full (h.lower_le hil hl (Nat.le_of_lt xy) hy' ((posUp _).mp pos))).score

def initial : Scores := fun _ x _ => x + 1

theorem initial_valid (s n : Nat) : Valid initial s n where
  layer := by
    intro i hi
    constructor
    · intros; exact Nat.zero_lt_succ _
    · intros; exact Nat.le_refl _
    · intro x y hxy _
      exact Nat.succ_lt_succ hxy
    · intros; rfl
  lower := by intros; rfl

/-- A finite sequence of legal preparations, together with the relocation
of *every* old point. There is no deletion during preparation. -/
inductive Prepare (s n : Nat) (D : Scores) : Nat → Scores → (Nat → Nat) → Prop
  | refl : Prepare s n D n D id
  | step {m : Nat} {E : Scores} {e : Nat → Nat} {c u k j : Nat} :
      Prepare s n D m E e → c < u → u < m → k < s → j + 1 ≤ E k c u →
      Prepare s n D (m + (u - c)) (copy E c u k j) (old c u ∘ e)

/-- A round ends with the removal of a nonempty suffix, possibly the
entire table. Outside the new width no entry is observed. -/
def Round (s n : Nat) (D : Scores) (m : Nat) (E : Scores) : Prop :=
  ∃ l F e, Prepare s n D l F e ∧ m < l ∧ E = F

namespace Prepare

variable {m l : Nat} {E F : Scores} {e f : Nat → Nat}

theorem one (hcu : c < u) (hu : u < n) (hk : k < s) (pay : j + 1 ≤ D k c u) :
    Prepare s n D (n + (u - c)) (copy D c u k j) (old c u) :=
  .step .refl hcu hu hk pay

theorem trans (p : Prepare s n D m E e) (q : Prepare s m E l F f) :
    Prepare s n D l F (f ∘ e) := by
  induction q with
  | refl => exact p
  | step _ hcu hu hk pay ih => exact .step ih hcu hu hk pay

theorem valid (p : Prepare s n D m E e) (h : Valid D s n) : Valid E s m := by
  induction p with
  | refl => exact h
  | step _ hcu hu hk pay ih => exact ih.copy hcu hu hk pay

theorem strict (p : Prepare s n D m E e) (lt : x < y) : e x < e y := by
  induction p with
  | refl => exact lt
  | step _ _ _ _ _ ih => exact old_strict ih

theorem mono (p : Prepare s n D m E e) (le : x ≤ y) : e x ≤ e y := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (p.strict lt)

theorem slot (p : Prepare s n D m E e) (hx : x < n) : e x < m := by
  induction p with
  | refl => exact hx
  | step _ _ _ _ _ ih => exact old_lt ih

theorem full (p : Prepare s n D m E e) (f : Full (D i) n x y) :
    Full (E i) m (e x) (e y) := by
  induction p with
  | refl => exact f
  | step _ hcu _ _ _ ih => exact ih.copy_old hcu

theorem ge (p : Prepare s n D m E e) (hxy : x ≤ y) : D i x y ≤ E i (e x) (e y) := by
  induction p with
  | refl => exact Nat.le_refl _
  | step q hcu _ _ _ ih =>
    simp only [copy, Function.comp_apply, copy_old hcu (q.mono hxy)]
    exact Nat.le_trans ih Score.updated_ge

theorem read (p : Prepare s n D m E e) (h : Valid D s n) (hi : i < s)
    (hxy : x ≤ y) (f : Full (D i) n a x) (val : D i a a ≤ D i x y) :
    E i (e a) (e a) ≤ E i (e x) (e y) := by
  induction p with
  | refl => exact val
  | step q hcu _ _ _ ih =>
    exact ((q.valid h).layer hi).copy_read hcu (q.mono hxy) (q.full f) ih

/-- For the row-transport hypothesis of ticket issuance. -/
theorem transport (p : Prepare s n D m E e) (h : Valid D s n) (hi : i < s)
    (hxy : x ≤ y) (val : Score.row (D i) a + 1 ≤ D i x y)
    (f : Full (D i) n a x) :
    Score.row (E i) (e a) + 1 ≤ E i (e x) (e y) := by
  have ha := Nat.lt_of_le_of_lt f.le f.valid
  rw [(h.layer hi).row ha] at val
  rw [((p.valid h).layer hi).row (p.slot ha)]
  exact p.read h hi hxy f val

end Prepare

end Scores
end OneY.PairPTO
