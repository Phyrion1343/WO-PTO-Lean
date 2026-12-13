import TBMS.PTO.Table

namespace TBMS.PTO.Fair
open Native Bands Geometry Relation Ordinal
noncomputable section
variable {L : Nat → Nat → Prop} [IsWellOrder Nat L] {M : HeightModel}
    {s : Stage L} {x y : Expr} {f : Nat → Nat} {m N t z : Nat}
    (d : s.Move)

def relocate (d : s.Move) (f : Nat → Nat) (z i : Nat) : Nat :=
  if i < d.u then f i else old (f d.c) z (f (i-(d.u-d.c)))

theorem relocate_left (f : Nat → Nat) (z : Nat) {i : Nat} (l : i < d.u) :
    relocate d f z i = f i := if_pos l

theorem tail_case {i : Nat} (l : i < d.result.n) (h : d.u ≤ i) :
    ∃ j, d.c ≤ j ∧ j < s.n ∧ i = old d.c d.u j := by
  have := d.cu
  change i < s.n+(d.u-d.c) at l
  refine ⟨i-(d.u-d.c),by omega,by omega,?_⟩
  rw [old_ge (by omega)]
  omega

variable (T : Marked M s m x f t)
include T

theorem relocate_old (z : Nat) {i : Nat} (l : i < s.n) :
    relocate d f z (old d.c d.u i) = old (f d.c) z (f i) := by
  by_cases g : i < d.c
  · rw [old_lt g,relocate_left d f z (g.trans d.cu),old_lt (T.lt g (d.cu.trans d.un))]
  rw [old_ge (by omega)]
  have := d.cu
  simp only [relocate,if_neg (show ¬i+(d.u-d.c)<d.u by omega),Nat.add_sub_cancel]

theorem after_cut {j : Nat} (c : d.c ≤ j) (l : j < s.n) : f d.c ≤ f j := by
  rcases c.eq_or_lt with rfl|g
  · exact le_rfl
  exact (T.lt g l).le

theorem relocate_tail (z : Nat) {i a : Nat} (l : i < s.n) (c : d.c ≤ i) :
    relocate d f z (old d.c d.u i) + a = old (f d.c) z (f i + a) := by
  have h := after_cut d T c l
  rw [relocate_old d T _ l,old_ge h,old_ge (by omega)]
  omega

variable (tz : t < z)
include tz

theorem relocated_sep {i j : Nat} (ij : i < j) (jn : j < d.result.n) :
    relocate d f z i + 1 < relocate d f z j := by
  by_cases l : j < d.u
  · rw [relocate_left d f z l,relocate_left d f z (ij.trans l)]
    exact T.sep ij (l.trans d.un)
  obtain ⟨b,cb,bn,rfl⟩ := tail_case d jn (by omega)
  have bd := after_cut d T cb bn
  rw [relocate_old d T z bn,old_ge bd]
  by_cases g : i < d.u
  · rw [relocate_left d f z g]
    have := T.bound (g.trans d.un)
    omega
  obtain ⟨a,ca,an,rfl⟩ := tail_case d (ij.trans jn) (by omega)
  rw [relocate_old d T z an,old_ge (after_cut d T ca an)]
  have := T.sep ((old_strict _ _).lt_iff_lt.mp ij) bn
  omega

variable (P : Copied M x y (f d.c) (f d.u) z (row L d.q))
include P

theorem relocated_short {i j a b : Nat} (in' : i < d.result.n) (jn : j < d.result.n)
    (al : a ≤ 1) (bl : b ≤ 1)
    (lt : relocate d f z i + a < relocate d f z j + b) :
    PTO.Edge M y 1 (relocate d f z i + a) (relocate d f z j + b) := by
  have ij : i ≤ j := by
    by_contra! l
    have := relocated_sep d T tz l in'
    omega
  by_cases l : j < d.u
  · have g := ij.trans_lt l
    rw [relocate_left d f z l,relocate_left d f z g] at lt ⊢
    have := T.bound (l.trans d.un)
    exact P.left (by omega) (T.short (g.trans d.un) (l.trans d.un) al bl lt)
  obtain ⟨k,ck,kn,rfl⟩ := tail_case d jn (by omega)
  rw [relocate_tail d T z kn ck] at lt ⊢
  have kt := T.bound kn
  by_cases g : i < d.u
  · rw [relocate_left d f z g]
    have e := T.sep g d.un
    have toZ := P.join (row_one (L:=L) _) (T.short (g.trans d.un) d.un al
      (show 0 ≤ 1 by decide) (by omega))
    have le : f d.c ≤ f k + b := (after_cut d T ck kn).trans (Nat.le_add_right _ _)
    rcases le.eq_or_lt with eq|l
    · rw [← eq,old_cut (by have := T.bound (d.cu.trans d.un); omega)]
      exact toZ
    have r := P.right (by show f k+b < z; omega)
      (T.short (d.cu.trans d.un) kn (show 0 ≤ 1 by decide) bl l)
    have := T.bound (d.cu.trans d.un)
    rw [Nat.add_zero,old_cut (by omega)] at r
    exact toZ.trans r
  obtain ⟨h,ch,hn,rfl⟩ := tail_case d in' (by omega)
  rw [relocate_tail d T z hn ch] at lt ⊢
  exact P.right (by omega) (T.short hn kn al bl ((old_strict _ _).lt_iff_lt.mp lt))

end
end TBMS.PTO.Fair

