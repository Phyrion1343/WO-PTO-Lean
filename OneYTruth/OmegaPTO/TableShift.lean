import OneYTruth.OmegaPTO.TableKeys

/-!
# Transport across an inserted batch

In old coordinates an inserted label is rounded up to the old cut.
After the first such coordinate, the whole remaining suffix must be
replaced, even if some later coordinate is itself an old label.
-/
namespace OmegaY.PTO

def old (c u x : Nat) := if x < c then x else x + (u-c)

variable {K c u x y : Nat}

theorem old_strict (c u : Nat) : StrictMono (old c u) := by
  intro x y h
  unfold old
  split_ifs <;> omega

theorem old_lt (h : x < c) : old c u x = x := if_pos h
theorem old_ge (h : c ≤ x) : old c u x = x+(u-c) := if_neg h.not_gt
theorem old_cut (cu : c < u) : old c u c = u := by rw [old_ge le_rfl]; omega

namespace Word

def shift (c u : Nat) (t : Word K) : Word K := toLex fun i => old c u (t i)

variable {t s : Word K}

theorem shift_strict (c u : Nat) : StrictMono (shift (K := K) c u) := by
  intro a b h
  obtain ⟨i,p,e⟩ := h
  exact ⟨i,fun j hj => congrArg (old c u) (p j hj),old_strict c u e⟩

theorem Fits.shift (h : Fits t x) (c u : Nat) : Fits (Word.shift c u t) (old c u x) :=
  ⟨(old_strict c u).monotone.comp h.1,fun i => (old_strict c u).monotone (h.2 i)⟩

theorem shift_fixed (h : Fits t x) (xc : x < c) : shift c u t = t :=
  funext fun i => old_lt ((h.2 i).trans_lt xc)

def Gap (c u x : Nat) := c ≤ x ∧ x < u

private theorem shift_gap {j : Fin K} (f : Fits t (old c u x)) (cu : c < u)
    (g : Gap c u (t j)) (before : ∀ i, i < j → ¬Gap c u (t i)) :
    ∃ s : Word K, s.Fits x ∧ (∀ l : Word K, Monotone (ofLex l) →
      (t ≤ shift c u l ↔ s ≤ l)) := by
  have cx : c ≤ x := by
    have := f.2 j
    unfold old at this
    unfold Gap at g
    split at this <;> omega
  have pre (i) (h : i < j) : t i < c := by
    have ne := before i h
    have le : t i ≤ t j := f.1 h.le
    unfold Gap at g ne
    omega
  let s : Word K := toLex fun i => if i < j then t i else c
  have early (i) (h : i < j) : s i = t i := if_pos h
  have late (i) (h : ¬ i < j) : s i = c := if_neg h
  have p (i) (h : i < j) : shift c u s i = t i :=
    (congrArg (old c u) (early i h)).trans (old_lt (pre _ h))
  have lt : t < shift c u s := by
    refine ⟨j,fun i ij => (p i ij).symm,?_⟩
    change t j < old c u (s j)
    rw [late _ (lt_irrefl _),old_cut cu]
    exact g.2
  refine ⟨s,⟨?_,?_⟩,fun l hl => ⟨?_,fun e => lt.le.trans ((shift_strict c u).monotone e)⟩⟩
  · intro i k ik
    change s i ≤ s k
    by_cases kj : k < j
    · rw [early k kj,early i (ik.trans_lt kj)]
      exact f.1 ik
    · rw [late k kj]
      by_cases ij : i < j
      · rw [early i ij]
        exact (pre i ij).le
      · exact (late i ij).le
  · intro i
    by_cases ij : i < j
    · rw [early i ij]
      exact (pre i ij).le.trans cx
    · rw [late i ij]; exact cx
  · intro e
    by_contra! bad
    obtain ⟨i,r,w⟩ := bad
    apply e.not_gt
    refine ⟨i,?_,?_⟩
    · intro k ki
      have kj : k < j := by
        by_contra no
        have lk : l k = c := (r k ki).trans (late k no)
        have li : l i < c := lt_of_lt_of_eq w (late i (by exact fun h => no (ki.trans h)))
        have le : l k ≤ l i := hl ki.le
        omega
      exact (congrArg (old c u) (r k ki)).trans (p k kj)
    · change old c u (l i) < t i
      change l i < s i at w
      by_cases ij : i < j
      · rw [early i ij] at w
        rw [old_lt (w.trans (pre i ij))]
        exact w
      · rw [late i ij] at w
        rw [old_lt w]
        exact w.trans_le (g.1.trans (f.1 (le_of_not_gt ij)))

/-- The old threshold exists for every admissible post-insertion test. -/
theorem round_old (f : Fits t (old c u x)) (cu : c < u) :
    ∃ s : Word K, s.Fits x ∧ (∀ l : Word K, Monotone (ofLex l) →
      (t ≤ shift c u l ↔ s ≤ l)) := by
  classical
  by_cases h : ∃ i, Gap c u (t i)
  · let S := Finset.univ.filter fun i => Gap c u (t i)
    have ok (i : Fin K) : i ∈ S ↔ Gap c u (t i) := by simp [S]
    have ne : S.Nonempty := h.imp fun i l => (ok i).mpr l
    exact shift_gap f cu ((ok _).mp (S.min'_mem ne))
      fun i ij gi => ij.not_ge (S.min'_le _ ((ok i).mpr gi))
  · let s : Word K := toLex fun i => if t i < c then t i else t i - (u-c)
    have eq : shift c u s = t := by
      funext i
      have no : ¬ Gap c u (t i) := fun a => h ⟨i,a⟩
      unfold Gap at no
      change old c u (if t i < c then t i else t i - (u-c)) = t i
      unfold old
      split_ifs <;> omega
    refine ⟨s,⟨?_,?_⟩,fun l _ => ?_⟩
    · intro i j ij
      apply (old_strict c u).le_iff_le.mp
      change shift c u s i ≤ shift c u s j
      rw [eq]
      exact f.1 ij
    · intro i
      apply (old_strict c u).le_iff_le.mp
      change shift c u s i ≤ _
      rw [eq]
      exact f.2 i
    · rw [← eq,(shift_strict c u).le_iff_le]

end Word

namespace Price

def shift (c u : Nat) (m : Price K) : Price K := m.map (Word.shift c u)

variable {t s : Word K} {m : Price K}

theorem Valid.shift (h : Valid x m) (c u : Nat) : Valid (old c u x) (Price.shift c u m) := by
  cases m using WithBot.recBotCoe with
  | bot => exact valid_bot _
  | coe l => exact valid_coe ((h l rfl).shift _ _)

theorem shift_fixed (h : Valid x m) (xc : x < c) : shift c u m = m := by
  cases m using WithBot.recBotCoe with
  | bot => rfl
  | coe l => exact congrArg WithBot.some (Word.shift_fixed (h l rfl) xc)

theorem le_shift (c u : Nat) (t : Word K) (m : Price K) :
    ↑(Word.shift c u t) ≤ shift c u m ↔ ↑t ≤ m := by
  cases m using WithBot.recBotCoe with
  | bot => simp [shift]
  | coe l =>
    simp only [shift,WithBot.map_coe,WithBot.coe_le_coe,(Word.shift_strict c u).le_iff_le]

theorem round_old (f : t.Fits (old c u x)) (cu : c < u) :
    ∃ s : Word K, s.Fits x ∧ ∀ {y} {m : Price K}, Valid y m →
      (↑t ≤ shift c u m ↔ ↑s ≤ m) := by
  obtain ⟨s,fs,e⟩ := Word.round_old f cu
  refine ⟨s,fs,?_⟩
  intro y m h
  cases m using WithBot.recBotCoe with
  | bot => simp [shift]
  | coe l =>
    simp only [shift,WithBot.map_coe,WithBot.coe_le_coe]
    exact e _ (h l rfl).1

end Price
end OmegaY.PTO
#print axioms OmegaY.PTO.Price.round_old

