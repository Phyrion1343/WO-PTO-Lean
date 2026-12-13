import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# Finite monotone keys and the full-price predecessor

A bottom price denotes absence. The threshold on a genuine key may
depend on the sender. In particular the tail after a debit is refilled
with the *sender*, even when it is strictly later than the cut.
-/
namespace OmegaY.PTO

abbrev Word (K : Nat) := Lex (Fin K → Nat)
abbrev Price (K : Nat) := WithBot (Word K)

variable {K a b c u x : Nat}

namespace Word
def Fits (t : Word K) (a : Nat) : Prop :=
  Monotone (ofLex t) ∧ ∀ i, t i ≤ a

def full (K a : Nat) : Word K := toLex fun _ => a

theorem full_fits (K a) : Fits (full K a) a :=
  ⟨fun _ _ _ => le_rfl,fun _ => le_rfl⟩

variable {t s H : Word K}

theorem Fits.le_full (f : Fits t a) : t ≤ full K a :=
  Pi.toLex_monotone f.2

theorem Fits.mono (f : Fits t a) (l : a ≤ b) : Fits t b :=
  ⟨f.1,fun i => (f.2 i).trans l⟩

def cut (a : Nat) (s : Word K) : Word K := toLex fun i => min (s i) a

theorem cut_fits (h : Fits s b) (a : Nat) : Fits (cut a s) a :=
  ⟨fun _ _ ij => min_le_min (h.1 ij) le_rfl,fun _ => min_le_right _ _⟩

theorem cut_le (a : Nat) (s : Word K) : cut a s ≤ s :=
  Pi.toLex_monotone (fun _ => min_le_left _ _)

theorem le_cut (f : Fits t a) (m : Monotone (ofLex s)) : t ≤ cut a s ↔ t ≤ s := by
  refine ⟨fun h => h.trans (cut_le _ _),?_⟩
  intro h
  by_contra! bad
  obtain ⟨i,e,l⟩ := bad
  have l' : s i < t i := by
    change min (s i) a < t i at l
    have := f.2 i
    omega
  have p : s < t := by
    refine ⟨i,fun j ij => ?_,l'⟩
    have eq := e j ij
    have sm : s j ≤ s i := m ij.le
    change min (s j) a = t j at eq
    have tx : t j ≤ t i := f.1 ij.le
    have ti := f.2 i
    change s j = t j
    omega
  exact p.not_ge h

/-- A coordinate can be lowered while retaining the preceding prefix. -/
def CanLower (H : Word K) (j : Fin K) : Prop :=
  0 < H j ∧ ∀ i, i < j → H i < H j

def Last (H : Word K) (j : Fin K) : Prop :=
  CanLower H j ∧ ∀ i, CanLower H i → i ≤ j

theorem last_exists (h : ∃ j, CanLower H j) : ∃ j, Last H j := by
  classical
  let S := Finset.univ.filter (CanLower H)
  have ok (i : Fin K) : i ∈ S ↔ CanLower H i := by simp [S]
  have ne : S.Nonempty := h.imp fun i l => (ok i).mpr l
  exact ⟨S.max' ne,(ok _).mp (S.max'_mem _),fun _ v => S.le_max' _ ((ok _).mpr v)⟩

def debit (H : Word K) (x : Nat) (j : Fin K) : Word K :=
  toLex fun i => if i < j then H i else if i = j then H i - 1 else x

theorem debit_lt (l : CanLower H j) (x : Nat) : debit H x j < H := by
  refine ⟨j,fun i ij => ?_,?_⟩
  · simp [debit,ij]
  · simp [debit]
    have := l.1
    omega

theorem debit_fits (l : CanLower H j) (f : Fits H x) : Fits (debit H x j) x := by
  have p (i : Fin K) (ij : i < j) : H i < H j := l.2 i ij
  constructor
  · intro a b ab
    have h : H a ≤ H b := f.1 ab
    have := f.2 a
    simp only [debit,ofLex_toLex]
    have low : a < j → H a < H b ∨ b ≠ j := fun aj => by
      by_cases eq : b = j
      · exact .inl (eq.symm ▸ p a aj)
      · exact .inr eq
    split_ifs <;> omega
  · intro i
    have := f.2 i
    simp only [debit,Pi.toLex_apply]
    split_ifs <;> omega

theorem lower_of_lt (f : Fits t x) (h : t < H) :
    ∃ i, CanLower H i ∧ (∀ j, j < i → t j = H j) ∧ t i < H i := by
  obtain ⟨i,p,e⟩ := h
  refine ⟨i,⟨lt_of_le_of_lt (Nat.zero_le _) e,fun j ji => ?_⟩,p,e⟩
  rw [← p j ji]
  exact lt_of_le_of_lt (f.1 ji.le) e

theorem le_debit (l : Last H j) (f : Fits t x) : t ≤ debit H x j ↔ t < H := by
  refine ⟨fun e => e.trans_lt (debit_lt l.1 _),fun h => ?_⟩
  obtain ⟨i,low,e,v⟩ := lower_of_lt f h
  rcases lt_or_eq_of_le (l.2 _ low) with ij|rfl
  · apply le_of_lt
    refine ⟨i,fun k ki => ?_,?_⟩
    · simp [debit,ki.trans ij,e k ki]
    · simp [debit,ij,v]
  apply Pi.toLex_monotone
  intro k
  have b := f.2 k
  change t k ≤ if k < i then H k else if k = i then H k - 1 else x
  split_ifs with h h
  · exact (e k h).le
  · subst k
    omega
  · exact b

open scoped Classical in
noncomputable def delta (H : Word K) (x : Nat) : Price K :=
  if h : ∃ i, Last H i then ↑(debit H x h.choose) else ⊥

theorem delta_of_last (l : Last H j) (x : Nat) : delta H x = ↑(debit H x j) := by
  let h : ∃ i, Last H i := ⟨j,l⟩
  rw [delta,dif_pos h,le_antisymm (l.2 _ h.choose_spec.1) (h.choose_spec.2 _ l.1)]

theorem le_delta (f : Fits t x) : ↑t ≤ delta H x ↔ t < H := by
  by_cases h : ∃ i, CanLower H i
  · obtain ⟨j,l⟩ := last_exists h
    rw [delta_of_last l, WithBot.coe_le_coe]
    exact le_debit l f
  · rw [delta,dif_neg (show ¬∃ i, Last H i from fun ⟨i,v⟩ => h ⟨i,v.1⟩)]
    exact iff_of_false (WithBot.not_coe_le_bot _) fun lt =>
      h ((lower_of_lt f lt).imp fun _ k => k.1)

end Word

namespace Price
def Valid (a : Nat) (m : Price K) : Prop := ∀ t : Word K, m = ↑t → t.Fits a

def clip (a : Nat) (m : Price K) : Price K := m.map (Word.cut a)

variable {t : Word K} {m n : Price K}

theorem valid_bot (a : Nat) : Valid (K := K) a ⊥ := fun _ e => (WithBot.coe_ne_bot e.symm).elim

theorem valid_coe (h : t.Fits a) : Valid (K := K) a ↑t := by
  intro s e
  exact WithBot.coe_eq_coe.mp e ▸ h

theorem Valid.min (h : Valid a m) (g : Valid a n) : Valid a (min m n) := by
  rcases le_total m n with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

theorem Valid.clip (h : Valid b m) (a : Nat) : Valid a (Price.clip a m) := by
  cases m using WithBot.recBotCoe with
  | bot => exact valid_bot _
  | coe s => exact valid_coe (Word.cut_fits (h s rfl) _)

theorem Valid.le_clip (h : Valid b m) (f : t.Fits a) : ↑t ≤ Price.clip a m ↔ ↑t ≤ m := by
  cases m using WithBot.recBotCoe with
  | bot => rfl
  | coe s =>
    change ↑t ≤ (↑(Word.cut a s) : Price K) ↔ ↑t ≤ (↑s : Price K)
    rw [WithBot.coe_le_coe, WithBot.coe_le_coe]
    exact Word.le_cut f (h s rfl).1

theorem valid_delta {H : Word K} (f : H.Fits x) : Valid x (Word.delta H x) := by
  rw [Word.delta]
  split
  · next h => exact valid_coe (Word.debit_fits h.choose_spec.1 f)
  · exact valid_bot _

end Price
end OmegaY.PTO
#print axioms OmegaY.PTO.Word.le_delta
#print axioms OmegaY.PTO.Price.Valid.le_clip

