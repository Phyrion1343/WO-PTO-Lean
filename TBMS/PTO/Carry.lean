import TBMS.PTO.Relocate

namespace TBMS.PTO.Fair
open Native Bands Geometry Relation Ordinal
noncomputable section
variable {L : Nat → Nat → Prop} [IsWellOrder Nat L] {M : HeightModel}
    {s : Stage L} {x y : Expr} {f : Nat → Nat} {m N t z : Nat}
    (d : s.Move) (T : Marked M s m x f t) (tz : t < z)
    (P : Copied M x y (f d.c) (f d.u) z (row L d.q))
include T tz P

theorem carry : Table M d.result y (relocate d f z) := by
  have cn := d.cu.trans d.un
  have cf := T.bound cn
  have small {i : Nat} (l : i < s.n) : f i < z := (Nat.lt_succ_self _).trans
    ((T.bound l).trans tz)
  obtain ⟨_,pe,en⟩ := s.good.valid s.pulse
  have pn := pe.trans en
  have pub (q) : PTO.Edge M y (row L q) (relocate d f z (old d.c d.u (s.pos 0)))
      (relocate d f z (old d.c d.u (s.pos 1))) := by
    rw [relocate_old d T _ pn,relocate_old d T _ en]
    exact P.right (small en) (T.pub q)
  have keep {i j q : Nat} (a : s.A q i j) :
      PTO.Edge M y (row L q) (relocate d f z (old d.c d.u i))
        (relocate d f z (old d.c d.u j)) := by
    obtain ⟨_,ij,jn⟩ := s.good.valid a
    rw [relocate_old d T _ (ij.trans jn),relocate_old d T _ jn]
    exact P.right (small jn) (T.facts a)
  refine ⟨fun _ _ => relocated_sep d T tz,fun _ _ _ _ => relocated_short d T tz P,?_,?_⟩
  · intro i a b e
    change Fire L s.A s.n (s.pos 0) (s.pos 1) d.q d.c d.u i a b at e
    cases e with
    | keep g => exact keep g
    | copy g h =>
      rw [relocate_left d _ _ ((s.good.valid g).2.1.trans h),relocate_left d _ _ h]
      exact P.left (small (h.trans d.un)) (T.facts g)
    | endpoint g h =>
      rw [relocate_left d _ _ (s.good.valid g).2.1,relocate_old d T z cn,
        old_cut (small cn)]
      exact P.join (row_lt h) (T.facts g)
    | weak g _ l => exact (keep g).lower (row_lt l).le
    | trans a b => exact (keep a).trans (keep b)
    | publicEdge _ => exact pub _
  · intro q
    have two : 1 < s.n := by omega
    rw [d.position (Nat.zero_lt_of_lt two),d.position two]
    exact pub q

theorem carry_mark : Marked M d.result (old d.c d.u m) y
    (relocate d f z) (old (f d.c) z t) := by
  have cn := d.cu.trans d.un
  have cf := T.bound cn
  have cut : old (f d.c) z (f d.c) = z := old_cut (by omega)
  have m' := T.mark
  have r : old d.c d.u m < d.result.n := by
    change old d.c d.u m < s.n + (d.u-d.c)
    unfold old OneY.PairPTO.Price.old
    split <;> omega
  refine ⟨carry d T tz P,P.dom,r,?_,?_⟩
  · intro i a l al
    by_cases g : i < d.u
    · rw [relocate_left d f z g]
      have := T.sep g d.un
      have e := T.short (g.trans d.un) d.un al (show 0 ≤ 1 by decide) (by omega)
      have p := P.join (zero_lt_one.trans (row_one (L:=L) _)) (e.lower zero_le)
      have q := P.right tz (T.floor cn (show 0 ≤ 1 by decide))
      rw [Nat.add_zero,cut] at q
      exact p.trans q
    obtain ⟨k,ck,kn,rfl⟩ := tail_case d l (by omega)
    rw [relocate_tail d T z kn ck]
    exact P.right tz (T.floor kn al)
  · intro i l
    by_cases g : i < d.u
    · rw [relocate_left d f z g]
      by_cases h : i < d.c
      · have b : i ≤ m := by
          have v := (old_strict d.c d.u).le_iff_le (a:=i) (b:=m)
          rw [old_lt h] at v
          exact v.mp l
        rw [← old_lt (u:=z) (T.lt h cn)]
        exact P.right tz (T.high b)
      have cm : d.c ≤ m := by
        by_contra! b
        rw [old_lt b] at l
        omega
      have := T.sep g d.un
      have e := T.short (g.trans d.un) d.un (show 0 ≤ 1 by decide) (show 0 ≤ 1 by decide)
        (by omega)
      have q := P.right tz (T.high cm)
      rw [cut] at q
      exact (P.join (row_one _) e).trans q
    obtain ⟨k,ck,kn,rfl⟩ := tail_case d (l.trans_lt r) (by omega)
    rw [relocate_old d T z kn]
    exact P.right tz (T.high ((old_strict _ _).le_iff_le.mp l))

end
end TBMS.PTO.Fair

