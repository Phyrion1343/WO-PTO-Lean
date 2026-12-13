import OneY.PairPTO.Issue
import OneY.PairPTO.Migration

/-!
# Private pairs and the supply rail

Every protected head has two witnesses before the next semantic point.
An auxiliary operation may insert other protected points in this interval.
The original two witnesses remain usable since preparations preserve
every old named score. Main copies have **semantic** endpoints, so they
never split a chosen triple. We therefore need no spacing condition
between two nonsemantic heads.
-/

namespace OneY.PairPTO.Scores

open Score (Full)
open Migration
open Price (old old_of_lt old_of_ge old_cut old_strict)

structure Packed (D : Scores) (s z n : Nat) (C : Nat → Nat) (p t : Nat) : Prop where
  pair : ∃ x y, Private D s z (C p) t x y ∧ ∀ {a}, a < n → t < C a → y < C a
  rail : ∀ {a}, a < n → C a ≤ t → Full (D 0) z (C a) t

namespace Packed

variable {D E : Scores} {s z w n p t x y q c u k j v : Nat} {C e : Nat → Nat}

theorem bound (b : Packed D s z n C p t) : t < z := by
  obtain ⟨_, _, priv, _⟩ := b.pair
  exact Nat.lt_trans priv.left (Nat.lt_trans priv.right priv.bound)

theorem initial (s : Nat) (hp : p < n) :
    Packed Scores.initial s (3 * n) n (fun a => 3 * a) p (3 * p) := by
  refine ⟨⟨3 * p + 1, 3 * p + 2, Private.initial (by omega), ?_⟩, ?_⟩
  · intro a _ h
    change 3 * p < 3 * a at h
    change 3 * p + 2 < 3 * a
    omega
  · intro a _ h
    exact ⟨h, by omega, rfl⟩

theorem frame (b : Packed D s z n C p t)
    (eq : ∀ i x y, y < z → E i x y = D i x y) : Packed E s z n C p t := by
  have full : ∀ {v x y}, Full (D v) z x y → Full (E v) z x y := by
    intro v x y f
    refine ⟨f.le, f.valid, ?_⟩
    rw [eq _ _ _ f.valid, eq _ _ _ (Nat.lt_of_le_of_lt f.le f.valid), f.score]
  obtain ⟨x, y, priv, clear⟩ := b.pair
  have xz := Nat.lt_trans priv.right priv.bound
  refine ⟨⟨x, y, ⟨priv.lower, priv.left, priv.right, priv.bound, ?_, ?_, full priv.supply, ?_⟩,
    clear⟩, fun hn hle => full (b.rail hn hle)⟩
  · rw [eq _ _ _ xz]
    exact priv.topLeft
  · rw [eq _ _ _ priv.bound]
    exact priv.topRight
  · rw [eq _ _ _ (Nat.lt_of_le_of_lt priv.lower b.bound), eq _ _ _ priv.bound]
    exact priv.read

theorem preserve (b : Packed D s z n C p t) (h : Valid D s z) (hs : 1 < s)
    (prep : Prepare s z D w E e) : Packed E s w n (e ∘ C) p (e t) := by
  obtain ⟨x, y, priv, clear⟩ := b.pair
  refine ⟨⟨e x, e y, priv.preserve h hs prep, ?_⟩, ?_⟩
  · intro a ha hlt
    exact prep.strict (clear ha (Nat.lt_of_not_ge (fun le => Nat.not_le_of_lt hlt (prep.mono le))))
  · intro a ha hle
    exact prep.full (b.rail ha (Nat.le_of_not_gt (fun lt => Nat.not_le_of_lt (prep.strict lt) hle)))

theorem issue (b : Packed D s z n C p t) (h : Valid D s z) (hs : 1 < s)
    (inc : ∀ {a b}, a < b → b < n → C a < C b) (hpq : q < p) (hpn : p < n) :
    ∃ w E e x y, Issued D E s z w (C q) t x y e ∧ Packed E s w n (e ∘ C) q t := by
  obtain ⟨x, y, priv, _⟩ := b.pair
  have tx := h.lower_le (by omega : 0 < s - 1) (by omega) (Nat.le_of_lt priv.left)
    (Nat.lt_trans priv.right priv.bound) priv.topLeft
  have v := h.layer (by omega : 0 < s)
  have early := inc hpq hpn
  have qt := Nat.lt_of_lt_of_le early priv.lower
  have qx := (b.rail (Nat.lt_trans hpq hpn) (Nat.le_of_lt qt)).trans tx v
  obtain ⟨w, E, e, issued⟩ := priv.issue h hs early qx
  refine ⟨w, E, e, x, y, issued, ⟨x, y, issued.package, ?_⟩, ?_⟩
  · intro a ha hlt
    have le : t ≤ C a := Nat.le_of_not_gt (fun l => Nat.not_lt_of_ge
      (Nat.le_of_lt (issued.gap.left l)) hlt)
    exact Nat.lt_of_lt_of_le issued.disjoint (issued.prep.mono le)
  · intro a ha hle
    have lt : C a < t := Nat.lt_of_not_ge (fun l => Nat.not_le_of_lt
      (Nat.lt_of_lt_of_le issued.gap.right (issued.prep.mono l)) hle)
    have at' := b.rail ha (Nat.le_of_lt lt)
    exact (issued.incoming lt at' (at'.trans tx v)).1

private theorem input (b : Packed D s z n C p t)
    (inc : ∀ {a b}, a < b → b < n → C a < C b) (hcu : c < u) (hu : u < n)
    (hp : p < u) (ht : t < C u) :
    Packed (Scores.copy D (C c) (C u) k j) s (z + (C u - C c)) (n + (u - c))
      (roles C c u) p t := by
  obtain ⟨x, y, priv, clear⟩ := b.pair
  let F := Scores.copy D (C c) (C u) k j
  have internal : ∀ {i a r}, r < C u → F i a r = D i a r :=
    fun h => Score.copy_internal h
  have full : ∀ {a r}, r < C u → Full (D 0) z a r → Full (F 0) (z + (C u - C c)) a r := by
    intro a r hr f
    refine ⟨f.le, Nat.lt_of_lt_of_le f.valid (Nat.le_add_right _ _), ?_⟩
    rw [internal hr, internal (Nat.lt_of_le_of_lt f.le hr), f.score]
  have yu := clear hu ht
  have xu := Nat.lt_trans priv.right yu
  have pu := Nat.lt_of_le_of_lt priv.lower ht
  have pkg : Private F s (z + (C u - C c)) (roles C c u p) t x y := by
    rw [roles_input hp]
    refine ⟨priv.lower, priv.left, priv.right, Nat.lt_of_lt_of_le priv.bound (Nat.le_add_right _ _),
      ?_, ?_, full xu priv.supply, ?_⟩
    · rw [internal xu]
      exact priv.topLeft
    · rw [internal yu]
      exact priv.topRight
    · rw [internal pu, internal yu]
      exact priv.read
  refine ⟨⟨x, y, pkg, ?_⟩, ?_⟩
  · intro a ha hlt
    rcases Nat.lt_or_ge a u with au | ua
    · rw [roles_input au] at hlt ⊢
      exact clear (Nat.lt_trans au hu) hlt
    · exact Nat.lt_of_lt_of_le yu (role_ge hcu hu inc ua ha)
  · intro a ha hle
    rcases Nat.lt_or_ge a u with au | ua
    · rw [roles_input au] at hle ⊢
      exact full ht (b.rail (Nat.lt_trans au hu) hle)
    · exact False.elim (Nat.not_le_of_lt ht (Nat.le_trans (role_ge hcu hu inc ua ha) hle))

private theorem suffix (b : Packed D s z n C (origin c u p) t)
    (h : Valid D s z) (hs : 1 < s)
    (inc : ∀ {a b}, a < b → b < n → C a < C b) (hcu : c < u) (hu : u < n)
    (hklo : 0 < k) (hk : k < s) (pay : j + 1 ≤ D k (C c) (C u))
    (packedU : Packed D s z n C u (C u))
    (po : p < c ∨ u ≤ p) (ht : C c ≤ t) :
    Packed (Scores.copy D (C c) (C u) k j) s (z + (C u - C c)) (n + (u - c))
      (roles C c u) p (old (C c) (C u) t) := by
  have lt := inc hcu hu
  have uz := packedU.bound
  have prep := Prepare.one lt uz hk pay
  have oldPack := b.preserve h hs prep
  have mapped : roles C c u p = old (C c) (C u) (C (origin c u p)) := by
    rcases po with pc | up
    · have pu := Nat.lt_trans pc hcu
      rw [roles_input pu, origin_input pu, old_of_lt (inc pc (Nat.lt_trans hcu hu))]
    · exact roles_suffix up
  obtain ⟨x, y, priv, clear⟩ := oldPack.pair
  have cu : C u ≤ old (C c) (C u) t := by
    have := mono_old (c := C c) (u := C u) ht
    rw [old_cut lt] at this
    exact this
  refine ⟨⟨x, y, ?_, ?_⟩, ?_⟩
  · rw [mapped]
    exact priv
  · intro a ha hlt
    rcases Nat.lt_or_ge a u with au | ua
    · rw [roles_input au] at hlt
      exact False.elim (Nat.not_le_of_lt (Nat.lt_trans hlt (inc au hu)) cu)
    · rw [roles_suffix ua] at hlt ⊢
      exact clear (origin_bound hu ha) hlt
  · intro a ha hle
    rcases Nat.lt_or_ge a u with au | ua
    · rw [roles_input au] at hle ⊢
      have an := Nat.lt_trans au hu
      rcases Nat.lt_or_ge a c with ac | ca
      · have a' := inc ac (Nat.lt_trans hcu hu)
        have f := prep.full (b.rail an (Nat.le_trans (Nat.le_of_lt a') ht))
        rw [old_of_lt a'] at f
        exact f
      · have ax := mono_C inc ca an
        have au' := inc au hu
        have xu := packedU.rail an (Nat.le_of_lt au')
        have cy := b.rail (Nat.lt_trans hcu hu) ht
        exact (h.layer (Nat.lt_trans hklo hk)).copy_full_below lt uz ax au' hklo
          (h.lower hklo hk lt uz (by omega)) xu.score cy
    · rw [roles_suffix ua] at hle ⊢
      exact oldPack.rail (origin_bound hu ha) hle

/-- A semantic main copy keeps both private points together and gives
every earlier role (including newly copied roles) full supply to the
head. The view witnesses can be obtained for roles or for tickets. -/
theorem copy (b : Packed D s z n C (origin c u p) t)
    (h : Valid D s z) (hs : 1 < s)
    (inc : ∀ {a b}, a < b → b < n → C a < C b) (hcu : c < u) (hu : u < n)
    (hklo : 0 < k) (hk : k < s) (pay : j + 1 ≤ D k (C c) (C u))
    (packedU : Packed D s z n C u (C u)) (view : View C c u p v t) :
    Packed (Scores.copy D (C c) (C u) k j) s (z + (C u - C c)) (n + (u - c))
      (roles C c u) p v := by
  have eq := view.origin_eq
  rcases Nat.lt_or_ge v (C u) with vu | uv
  · have pu := Nat.lt_of_not_ge (fun ge => Nat.not_le_of_lt vu (view.large ge))
    rw [origin_input vu] at eq
    rw [origin_input pu, ← eq] at b
    exact b.input inc hcu hu pu vu
  · have po : p < c ∨ u ≤ p := by
      by_cases pc : p < c
      · exact Or.inl pc
      exact Or.inr (Nat.le_of_not_gt (fun lt => Nat.not_le_of_lt (view.new (by omega) lt).2 uv))
    have lt := inc hcu hu
    have ct : C c ≤ t := by rw [← eq]; exact origin_le uv lt
    have oldEq : old (C c) (C u) t = v := by rw [← eq, old_origin lt uv]
    rw [← oldEq]
    exact b.suffix h hs inc hcu hu hklo hk pay packedU po ct

end Packed
end OneY.PairPTO.Scores
