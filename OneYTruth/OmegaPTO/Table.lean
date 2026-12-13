import OneYTruth.OmegaPTO.TableShift

/-! A saturated finite table in physical coordinates. Only entries in
the upper triangle of the first n points at the first r layers are read. -/
namespace OmegaY.PTO

abbrev Table (K : Nat) := Nat → Nat → Nat → Price K

namespace Table
variable {K n r c u k i j x y z : Nat} {M : Table K} {H t : Word K}

def complete (K : Nat) : Table K := fun _ x _ => ↑(Word.full K x)

structure Valid (r n : Nat) (M : Table K) : Prop where
  shape : ∀ {i x y}, i < r → x ≤ y → y < n → Price.Valid x (M i x y)
  diag : ∀ {i x}, i < r → x < n → M i x x = ↑(Word.full K x)
  lower : ∀ {i j x y}, j < i → i < r → x ≤ y → y < n →
    M i x y ≠ ⊥ → M j x y = ↑(Word.full K x)
  triangle : ∀ {i x y z} {t : Word K}, i < r → x < y → y < z → z < n →
    t.Fits x → ↑t ≤ M i y z → (↑t ≤ M i x y ↔ ↑t ≤ M i x z)

theorem complete_valid (K r n : Nat) : Valid r n (complete K) where
  shape := fun _ _ _ => Price.valid_coe (Word.full_fits _ _)
  diag := fun _ _ => rfl
  lower := fun _ _ _ _ _ => rfl
  triangle := fun _ _ _ _ _ _ => Iff.rfl

structure Payment (r n : Nat) (M : Table K) (c u k : Nat) (H : Word K) : Prop
    extends Valid r n M where
  cu : c < u
  un : u < n
  kr : k < r
  pay : M k c u = ↑H

theorem Payment.fits (h : Payment r n M c u k H) : H.Fits c :=
  h.shape h.kr h.cu.le h.un H h.pay

/-- A price towards the old cut from the new batch. -/
noncomputable def leg (M : Table K) (u k : Nat) (H : Word K) (i x : Nat) : Price K :=
  if i < k then M i x u else if i = k then min (M i x u) (Word.delta H x) else ⊥

/-- MAX update. The insertion has length u-c and the old cut now lies at u. -/
noncomputable def fire (M : Table K) (c u k : Nat) (H : Word K) : Table K :=
  fun i x y => if y < u then M i x y
    else if x < c then Price.shift c u (M i x (y-(u-c)))
    else if x < u then min (leg M u k H i x)
      (Price.clip x (Price.shift c u (M i c (y-(u-c)))))
    else Price.shift c u (M i (x-(u-c)) (y-(u-c)))

theorem fire_internal (yu : y < u) : fire M c u k H i x y = M i x y :=
  if_pos yu

theorem Valid.fire_old (a : Valid r n M) (cu : c < u) (ir : i < r) (xy : x ≤ y)
    (yn : y < n) : fire M c u k H i (old c u x) (old c u y) = Price.shift c u (M i x y) := by
  by_cases yc : y < c
  · have xc := xy.trans_lt yc
    rw [old_lt yc,old_lt xc,fire_internal (yc.trans cu),Price.shift_fixed (a.shape ir xy yn) xc]
  rw [old_ge (le_of_not_gt yc),fire,if_neg (by omega : ¬ y+(u-c) < u), Nat.add_sub_cancel]
  by_cases xc : x < c
  · rw [old_lt xc,if_pos xc]
  · rw [old_ge (le_of_not_gt xc), if_neg (by omega : ¬x+(u-c)<c),
      if_neg (by omega : ¬x+(u-c)<u),Nat.add_sub_cancel]

theorem fire_cross (cu : c < u) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) :
    fire M c u k H i x (old c u y) =
      min (leg M u k H i x) (Price.clip x (Price.shift c u (M i c y))) := by
  rw [old_ge cy,fire,if_neg (by omega : ¬ y+(u-c)<u),if_neg cx.not_gt,if_pos xu,
    Nat.add_sub_cancel]

namespace Payment
variable (h : Payment r n M c u k H)
include h

theorem leg_valid (ir : i < r) (cx : c ≤ x) (xu : x < u) :
    Price.Valid x (leg M u k H i x) := by
  have a := h.shape ir xu.le h.un
  unfold leg
  split
  · exact a
  split
  · exact a.min (Price.valid_delta (h.fits.mono cx))
  · exact Price.valid_bot _

theorem cross_valid (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n) :
    Price.Valid x (fire M c u k H i x (old c u y)) := by
  rw [fire_cross h.cu cx xu cy]
  exact (h.leg_valid ir cx xu).min (((h.shape ir cy yn).shift _ _).clip _)

theorem cross_iff (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) (yn : y < n)
    (f : t.Fits x) :
    ↑t ≤ fire M c u k H i x (old c u y) ↔
      ↑t ≤ M i x u ∧ (i < k ∨ i = k ∧ t < H) ∧ ↑t ≤ Price.shift c u (M i c y) := by
  rw [fire_cross h.cu cx xu cy, le_min_iff,
    ((h.shape ir cy yn).shift _ _).le_clip f]
  unfold leg
  split_ifs with ik e
  · simp [ik]
  · simp [e,Word.le_delta f,and_assoc]
  · simp [ik,e]

theorem endpoint (ir : i < r) (cx : c ≤ x) (xu : x < u) (f : t.Fits x) :
    ↑t ≤ fire M c u k H i x (old c u c) ↔
      ↑t ≤ M i x u ∧ (i < k ∨ i = k ∧ t < H) := by
  rw [h.cross_iff ir cx xu le_rfl (h.cu.trans h.un) f,h.diag ir (h.cu.trans h.un)]
  have l : ↑t ≤ Price.shift (K := K) c u (↑(Word.full K c)) := by
    change ↑t ≤ (↑(Word.shift c u (Word.full K c)) : Price K)
    rw [WithBot.coe_le_coe]
    apply Pi.toLex_monotone
    intro a
    change t a ≤ old c u c
    rw [old_cut h.cu]
    exact (f.2 _).trans xu.le
  simp only [l,and_true]

theorem leg_lower (ji : j < i) (ir : i < r) (cx : c ≤ x) (xu : x < u)
    (cy : c ≤ y) (yn : y < n) (pos : fire M c u k H i x (old c u y) ≠ ⊥) :
    fire M c u k H j x (old c u y) = ↑(Word.full K x) := by
  rw [fire_cross h.cu cx xu cy] at pos ⊢
  have p : leg M u k H i x ≠ ⊥ :=
    fun e => pos (by rw [e,min_eq_left bot_le])
  have q : Price.shift c u (M i c y) ≠ ⊥ :=
    fun e => pos (by simp [e,Price.clip])
  have ik : i ≤ k := by
    by_contra! ki
    exact p (by simp [leg,ki.not_gt,ki.ne'])
  have ip : M i x u ≠ ⊥ := by
    intro e
    apply p
    simp [leg,e]
  have iy : M i c y ≠ ⊥ := fun e => q (by rw [e]; rfl)
  have full : Price.clip x (Price.shift (K := K) c u (↑(Word.full K c))) = ↑(Word.full K x) := by
    change (↑(Word.cut x (Word.shift c u (Word.full K c))) : Price K) = _
    apply congrArg WithBot.some
    funext a
    change min (old c u c) x = x
    rw [old_cut h.cu,min_eq_right xu.le]
  rw [leg,if_pos (ji.trans_le ik),h.lower ji ir xu.le h.un ip,h.lower ji ir cy yn iy,full,min_self]

theorem shift_lower (ji : j < i) (ir : i < r) (xy : x ≤ y) (yn : y < n)
    (pos : fire M c u k H i (old c u x) (old c u y) ≠ ⊥) :
    fire M c u k H j (old c u x) (old c u y) = ↑(Word.full K (old c u x)) := by
  rw [h.toValid.fire_old h.cu ir xy yn] at pos
  have p : M i x y ≠ ⊥ := fun e => pos (by rw [e]; rfl)
  rw [h.toValid.fire_old h.cu (ji.trans ir) xy yn,h.lower ji ir xy yn p]
  rfl

end Payment
end Table
end OmegaY.PTO

