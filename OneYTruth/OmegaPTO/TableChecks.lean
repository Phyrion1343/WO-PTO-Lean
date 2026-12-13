import OneYTruth.OmegaPTO.TableMixed

/-! Regression cases at K = 2. Both examples use only actual MAX
payments starting in the complete table. The second uses two layers.
-/
namespace OmegaY.PTO.Table.Checks

def pair (a b : Nat) : Word 2 := toLex fun j => if j.val = 0 then a else b

theorem shape {a b : Nat} (l : a ≤ b) : (pair a b).Fits b := by
  constructor
  · intro i j ij
    change (if i.val = 0 then a else b) ≤ (if j.val = 0 then a else b)
    split_ifs <;> omega
  · intro i
    change (if i.val = 0 then a else b) ≤ b
    split <;> omega

theorem begin_pay : Payment 2 6 (complete 2) 1 5 0 (Word.full 2 1) :=
  ⟨complete_valid _ _ _,by decide,by decide,by decide,rfl⟩

noncomputable def first : Table 2 := fire (complete 2) 1 5 0 (Word.full 2 1)

theorem debit (x : Nat) : Word.delta (Word.full 2 1) x = ↑(pair 0 x) := by
  have l : Word.Last (Word.full 2 1) 0 := by
    refine ⟨⟨Nat.zero_lt_succ _,fun i v => (Fin.not_lt_zero i v).elim⟩,fun i h => ?_⟩
    by_contra! bad
    exact Nat.lt_irrefl 1 (h.2 0 bad)
  rw [Word.delta_of_last l]
  congr 1
  funext i
  rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
  · rfl
  · simp [Word.debit,pair]

theorem first_price (x : Nat) (l : 1 ≤ x) (b : x < 5) :
    first 0 x 5 = ↑(pair 0 x) := by
  have p := fire_cross (M:=complete 2) (k:=0) (i:=0) (H:=Word.full 2 1)
    (show 1 < 5 by decide) l b (le_refl 1)
  have clip : Price.clip x (Price.shift 1 5 (complete 2 0 1 1)) =
      ↑(Word.full 2 x) := by
    change (↑(Word.cut x (Word.shift 1 5 (Word.full 2 1))) : Price 2) = _
    congr 1
    funext i
    change min 5 x = x
    exact min_eq_right b.le
  rw [clip] at p
  have le : (↑(pair 0 x) : Price 2) ≤ ↑(Word.full 2 x) :=
    WithBot.coe_le_coe.mpr (shape (Nat.zero_le x)).le_full
  simp only [leg,lt_self_iff_false,if_false,if_true,debit,complete,min_eq_right le,
    min_eq_left le] at p
  exact p

/-- Same-layer mixed component. The first fresh position is the second
coordinate, the strict payment decrease is at the first one. -/
theorem mixed : first 0 3 5 = ↑(pair 0 3) ∧
    Ticket 10 first 0 1 (pair 0 3) 3 ∧ Joined 10 first 0 (pair 0 3) 3 5 ∧
    Joined 6 (complete 2) 0 (Word.cut 1 (pair 0 3)) 1 1 := by
  have eq := first_price 3 (by decide) (by decide)
  have v : Valid 2 10 first := begin_pay.fired
  have e : Edge 10 first 0 (pair 0 3) 3 5 :=
    ⟨by decide,by decide,shape (by decide),eq.ge⟩
  have w := e.joined v (by decide)
  have a := ticket_of_edge v (show 0 < 2 by decide) (show 3 < 5 by decide)
    (show 5 < 10 by decide) eq 1
  have eq' : Word.head 1 (pair 0 3) = pair 0 3 :=
    funext fun i => Word.head_early _ (show i ≤ 1 by omega)
  rw [eq'] at a
  exact ⟨eq,a,w,(begin_pay.mixed_new (i:=0) (x:=3) (y:=1) (t:=pair 0 3)
    (by decide) (by decide) 1 (by decide) w).2.1⟩

theorem second_pay : Payment 2 10 first 2 4 1 (Word.full 2 2) :=
  ⟨begin_pay.fired,by decide,by decide,by decide,rfl⟩

/-- Positive lower-layer request with nonconstant key. The shifted
receiver leg is (0,4). Clipping yields (0,3), refilling with the
actual sender 3, even though the cut is at 2. -/
theorem clipped :
    fire first 2 4 1 (Word.full 2 2) 0 3 7 = ↑(pair 0 3) := by
  have p := fire_cross (M:=first) (k:=1) (i:=0) (H:=Word.full 2 2)
    (show 2 < 4 by decide) (show 2 ≤ 3 by decide) (by decide) (show 2 ≤ 5 by decide)
  have clip : Price.clip 3 (Price.shift 2 4 (↑(pair 0 2) : Price 2)) =
      ↑(pair 0 3) := by
    change (↑(Word.cut 3 (Word.shift 2 4 (pair 0 2))) : Price 2) = _
    congr 1
    funext i
    change min (old 2 4 (if i.val = 0 then 0 else 2)) 3 = if i.val = 0 then 0 else 3
    split <;> rfl
  rw [first_price 2 (by decide) (by decide),clip,leg,if_pos (show 0 < 1 by decide)] at p
  have le : (↑(pair 0 3) : Price 2) ≤ first 0 3 4 :=
    WithBot.coe_le_coe.mpr (shape (Nat.zero_le 3)).le_full
  rw [min_eq_right le] at p
  exact p

end OmegaY.PTO.Table.Checks
#print axioms OmegaY.PTO.Table.Checks.mixed
#print axioms OmegaY.PTO.Table.Checks.clipped

