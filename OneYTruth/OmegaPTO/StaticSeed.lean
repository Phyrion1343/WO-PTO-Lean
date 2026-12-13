import OneYTruth.OmegaPTO.StaticOrigin

/-! A direct finite support estimate for the two-column seed. The proof
works with the node's actual column c and bounds its coefficient by c+1.
It therefore remains valid after the last temporary column is removed. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion

variable {F : Frame} {M : Mountain} {K : Nat}

def Small (K limit : Nat) (a : Row) : Prop :=
  (∀ i, K < i → Row.coeff a i = 0) ∧ Row.coeff a K ≤ limit

theorem Small.mono {K m n : Nat} {a b : Row} (h : Small K n b) (ab : a ≤ b) (le : n ≤ m) :
    Small K m a := by
  have j : Row.jump 0 b ≤ K+1 :=
    Row.jump_le_iff.mpr fun i hi => (Row.coeff_zero i).trans (h.1 i hi).symm
  have j' := Row.jump_zero_monotone ab
  have a' : ∀ i, K < i → Row.coeff a i = 0 := by
    intro i l
    exact (Row.jump_le_iff.mp (j'.trans j) i l).symm.trans (Row.coeff_zero _)
  exact ⟨a', (Row.coeff_le_of_le_of_jump_le ab
    (Row.jump_le_iff.mpr fun i l => (a' i l).trans (h.1 i l).symm)).trans (h.2.trans le)⟩

private theorem coeff_one (i : Nat) : Row.coeff 1 i = if i = 0 then 1 else 0 :=
  Row.coeff_nat 1 i

private theorem real_zero (h : F.Normal) (a : F.Node) (col : a.1.val = 0) (r : Real a) :
    F.height a = 1 := by
  have idx : a.2.val = 1 := by
    by_contra ne
    have pos : 0 < a.2.val := r
    let u : F.Node := ⟨a.1,⟨a.2.val-1,by omega⟩⟩
    have ru : Real u := show 0 < a.2.val-1 by omega
    have up : F.upper u = some a :=
      Frame.upper_of_refs (before := u) (column := a.1.val) (index := a.2.val-1) rfl
        (congrArg (Ref.mk a.1.val) (Nat.sub_add_cancel pos).symm)
    obtain ⟨b,p,_⟩ := h.upper_step _ _ ru up
    have l := P_column_lt h.toOrdered p
    change b.1.val < a.1.val at l
    omega
  have eq : a.2 = ⟨1,by have := a.2.isLt; omega⟩ := Fin.ext idx
  change (F.cells a.1 a.2).row = 1
  rw [eq,h.bottom_row]

private theorem seed_step (h : F.Normal) (c : Fin F.width) (col : c.val ≤ 1)
    {B : Nat} (bot : F.value ⟨c,⟨1,h.length_ge_two c⟩⟩ ≤ B)
    (i : Nat) (hi : i < F.length c) (pos : 0 < i) :
    i - 1 + F.value ⟨c,⟨i,hi⟩⟩ ≤ B ∧
    (if i = 1 then F.height ⟨c,⟨i,hi⟩⟩ = 1
     else F.height ⟨c,⟨i,hi⟩⟩ = Row.bump 1 (i-2)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hz : i = 0
    · subst i
      exact ⟨by simpa using bot,by simp only; exact h.bottom_row c hi⟩
    let a : F.Node := ⟨c,⟨i,by omega⟩⟩
    let b : F.Node := ⟨c,⟨i+1,hi⟩⟩
    have real : Real a := Nat.pos_of_ne_zero hz
    obtain ⟨p,hp,row,val,_⟩ := h.upper_step a b real (Frame.upper_of_refs rfl rfl)
    have lp : p.1.val < c.val := P_column_lt h.toOrdered hp
    have vp := P_value h.toOrdered hp
    have pr := real_zero h p (by omega) (real_of_value_pos h.toOrdered vp.1)
    obtain ⟨ub,ar⟩ := ih (by omega) (by omega)
    constructor
    · change i+1-1 + F.value b ≤ B
      change i-1 + F.value a ≤ B at ub
      omega
    rw [if_neg (by omega : i+1 ≠ 1)]
    change F.height b = _
    rw [row,pr,Row.B,Row.bump_eq_of_jump_le (le_refl (Row.jump (F.height a) 1))]
    congr 1
    rw [Row.jump_comm]
    split at ar
    · change F.height a = 1 at ar
      rw [ar,Row.jump_self]; omega
    · change F.height a = Row.bump 1 (i-2) at ar
      rw [ar,Row.jump_bump]; omega

theorem reduced_seed_small (p : Preparation [1] (K+3)) (u : (Frame.ofMountain p.reduced).Node) :
    Small K (u.1.val+1) ((Frame.ofMountain p.reduced).height u) ∧
    Row.coeff ((Frame.ofMountain p.reduced).height u) K ≤ Row.coeff 1 K + 1 := by
  let F := Frame.ofMountain p.reduced
  have h := build_normal_of_success p.reduced_build
  rcases u with ⟨c,⟨i,hi⟩⟩
  have cw : c.val < p.reduced.size := c.isLt
  rw [p.reduced_size_eq] at cw
  change c.val < 1 + 1 at cw
  let u : F.Node := ⟨c,⟨i,hi⟩⟩
  change Small K (c.val+1) (F.height u) ∧ Row.coeff (F.height u) K ≤ _
  by_cases pos : 0 < i
  · have bot : F.value ⟨c,⟨1,h.length_ge_two c⟩⟩ ≤ K+2 := by
      let v : F.Node := ⟨c,⟨1,h.length_ge_two c⟩⟩
      have hc : ∃ b, ([1] ++ [(K+3)-1])[c.val]? = some b ∧ b ≤ K+2 := by
        rcases (show c.val = 0 ∨ c.val = 1 by omega) with e | e
        · exact ⟨1,by rw [e]; rfl,by omega⟩
        · exact ⟨K+2,by rw [e]; rfl,le_rfl⟩
      obtain ⟨b,hb,bl⟩ := hc
      obtain ⟨C,e,eb⟩ := build_bottom_at p.reduced_build hb
      obtain ⟨C',e',ei⟩ := cellAt_ok_iff.mp (cellAt_of_frame_node p.reduced v)
      have eq : C' = C := Option.some.inj (e'.symm.trans e)
      subst C'
      change C[1]? = some (F.cell v) at ei
      rw [bottomValue, ei, Option.map_some] at eb
      exact (Option.some.inj eb).le.trans bl
    have posv : 0 < F.value u := h.real_positive _ pos
    obtain ⟨ub,ar⟩ := seed_step h c (by omega) bot i hi pos
    change i-1 + F.value u ≤ K+2 at ub
    have d : i-2 ≤ K := by omega
    by_cases cz : c.val = 0
    · rw [real_zero h u cz pos]
      simp only [Small,coeff_one]
      split_ifs <;> simp <;> intros <;> omega
    split at ar
    · change F.height u = 1 at ar
      rw [ar]
      simp only [Small,coeff_one]
      split_ifs <;> simp <;> intros <;> omega
    · change F.height u = Row.bump 1 (i-2) at ar
      rw [ar]
      have b : Row.coeff (Row.bump 1 (i-2)) K ≤ Row.coeff 1 K + 1 := by
        rw [Row.coeff_bump]; split_ifs <;> omega
      refine ⟨⟨?_,b.trans ?_⟩,b⟩
      · intro j hj
        rw [Row.coeff_bump_high (by omega : i-2 < j),coeff_one,if_neg (by omega)]
      · rw [coeff_one]; split <;> omega
  · have hz : F.height u = 0 := by
      have e : i = 0 := by omega
      subst i
      change ((Frame.ofMountain p.reduced).cells c ⟨0,hi⟩).row = 0
      rw [h.phantom]
      rfl
    rw [hz]
    simp [Small]

end OmegaY.PTO

#print axioms OmegaY.PTO.reduced_seed_small
