import OneYTruth.OmegaPTO.FairExact
import OneYTruth.PairPTO.Exact
import OneY.PairPTO.Sentinel

/-! With zero key coordinates, one axis suffices. Row zero survives
every scheduled copy, and remains available for a later strict cut. -/
namespace OmegaY.PTO.Zero
open OneY.PairPTO Fair Keys
variable {r o c u n j x y : Nat} {D : Scores} {s : Stage 0 r}

def endAt (o : Nat) (s : Stage 0 r) := o + s.n
def col (o : Nat) (s : Stage 0 r) (x : Nat) := o + s.pos x

structure Mark (o : Nat) (s : Stage 0 r) (x : Nat) (D : Scores) : Prop where
  valid : Scores.Valid D 1 (endAt o s + 1)
  base : ∀ {a b}, o ≤ a → a ≤ b → b < endAt o s → 1 ≤ D 0 a b
  link : ∀ {j t a b}, s.A j t a b → j+2 ≤ D 0 (o+a) (o+b)
  live : x < s.n
  terminal : 1 ≤ D 0 (col o s x) (endAt o s)

theorem col_lt (h : x < s.n) : col o s x < endAt o s :=
  Nat.add_lt_add_left (s.slot h) _

theorem mark_start (r : Nat) :
    Mark (r+1) (atTime 0 r 0) 1 Scores.initial where
  valid := Scores.initial_valid _ _
  base := by intros; exact Nat.succ_le_succ (Nat.zero_le _)
  link := by
    intro j t a b h
    obtain ⟨l,_,rfl,rfl⟩ := (show seed 0 (r+1) j t a b from h)
    unfold Scores.initial
    omega
  live := (run 0 r 0).pulse.2.1
  terminal := Nat.succ_le_succ (Nat.zero_le _)

theorem plus_old (o c u x : Nat) :
    o + old c u x = OneY.PairPTO.Price.old (o+c) (o+u) (o+x) := by
  unfold old OneY.PairPTO.Price.old
  split_ifs <;> omega

theorem keep (h : c < u) (l : x ≤ y) :
    Scores.copy D c u 0 j 0 (OneY.PairPTO.Price.old c u x) (OneY.PairPTO.Price.old c u y)
      = D 0 x y := by
  rw [Scores.copy,Score.copy_old h l,Score.updated_above le_rfl]

theorem cross (h : c < u) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y) :
    Scores.copy D c u 0 j 0 x (OneY.PairPTO.Price.old c u y) =
      min (min j (D 0 x u)) (D 0 c y) := by
  rw [Scores.copy,Score.copy_cross h cx xu cy,Score.seam,Score.updated_above le_rfl]
  rfl

theorem base_copy (h : c < u) (oc : o ≤ c) (un : u < n)
    (base : ∀ {a b}, o ≤ a → a ≤ b → b < n → 1 ≤ D 0 a b)
    (ox : o ≤ x) (xy : x ≤ y) (yn : y < n+(u-c)) :
    1 ≤ Scores.copy D c u 0 (j+1) 0 x y := by
  unfold Scores.copy Score.copy
  split
  · exact base ox xy (by omega)
  split
  · exact base ox (by omega) (by omega)
  split
  · rw [Score.seam,Score.updated_above le_rfl]
    exact le_min (le_min (Nat.succ_le_succ (Nat.zero_le j)) (base ox (by omega) un))
      (base oc (by omega) (by omega))
  rw [Score.updated_above le_rfl]
  exact base (by omega) (by omega) (by omega)

theorem earlier_zero {i : Nat} {t q : Key 0 Nat} (e : Earlier j t i q) : j < i := by
  rcases e with h|⟨_,l⟩
  · exact h
  · exact (l.ne (by funext z; exact Fin.elim0 z)).elim

theorem Mark.pay (h : Mark o s x D) (d : s.Move) :
    ∃ E e, Scores.Prepare 1 (endAt o s+1) D (endAt o d.result+1) E e ∧
      Mark o d.result x E := by
  have cu := Nat.add_lt_add_left d.cu o
  have un : o+d.u < endAt o s := Nat.add_lt_add_left d.un o
  have a : s.A d.i d.key d.c d.u := d.ok.2.2.2
  have pay := h.link a
  have eq : endAt o d.result = endAt o s + ((o+d.u)-(o+d.c)) := by
    change o + (s.n + (d.u - d.c)) = o + s.n + _
    omega
  have p := Scores.Prepare.one cu (Nat.lt_succ_of_lt un) (show 0 < 1 by decide)
    (show (d.i+1)+1 ≤ D 0 (o+d.c) (o+d.u) from pay)
  rw [show endAt o s + 1 + (o+d.u-(o+d.c)) = endAt o d.result + 1 by omega] at p
  refine ⟨_,_,p,p.valid h.valid,?_,?_,h.live.trans d.grows,?_⟩
  · intro a b oa ab bn
    exact base_copy cu (Nat.le_add_right _ _) un h.base oa ab (by omega)
  · intro j t a b f
    obtain ⟨_,v,g,_⟩ := (show fire s.A d.i d.key d.c d.u j t a b from f)
    cases g with
    | retain l =>
      rw [plus_old,plus_old,keep cu (Nat.add_le_add_left (s.good.valid l).2.2.1.le _)]
      exact h.link l
    | internal l yu =>
      rw [Scores.copy,Score.copy_internal (Nat.add_lt_add_left yu _)]
      exact h.link l
    | endpoint l earlier =>
      have ji := earlier_zero earlier
      have xu := Nat.add_lt_add_left (s.good.valid l).2.2.1 o
      have src := h.link l
      have v := h.valid.layer (show 0 < 1 by decide)
      rw [plus_old]
      rcases lt_or_ge (o+a) (o+d.c) with ac|ca
      · rw [← OneY.PairPTO.Price.old_of_lt (u:=o+d.u) ac,keep cu ac.le]
        have e := v.same ac cu (Nat.lt_succ_of_lt un)
        omega
      · rw [cross cu ca xu le_rfl]
        have e := v.bound cu (Nat.lt_succ_of_lt un)
        omega
  · have lo := col_lt (o:=o) h.live
    have e : endAt o d.result = OneY.PairPTO.Price.old (o+d.c) (o+d.u) (endAt o s) := by
      rw [OneY.PairPTO.Price.old_of_ge (cu.trans un).le,eq]
    unfold col at lo
    rw [e,col,d.position h.live,plus_old,keep cu lo.le]
    exact h.terminal

end OmegaY.PTO.Zero
#print axioms OmegaY.PTO.Zero.Mark.pay
