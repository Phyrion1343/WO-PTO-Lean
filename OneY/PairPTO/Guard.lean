import OneY.PairPTO.Sentinel

/-!
# A marker preceding a shifted copy of a table

Subtract one with saturation to decode scores inside the copy. In
particular a newly introduced seam of physical score 1 decodes to an
absent relation. Repetitions use the relocated old marker each time.
-/
namespace OneY.PairPTO
open Scores

def PrefixEq (s n : Nat) (D E : Scores) : Prop :=
  ∀ {i x y}, i < s → x ≤ y → y < n → D i x y = E i x y

structure Guard (s c n : Nat) (D E : Scores) : Prop where
  edge : ∀ {y}, y < n → 0 < E 0 c (c+1+y)
  read : ∀ {i x y}, i < s → x ≤ y → y < n → E i (c+1+x) (c+1+y) - 1 = D i x y

namespace Guard
variable {s c n m k j u v : Nat} {D E F : Scores} {e : Nat → Nat}

theorem initial (s n : Nat) : Guard s 0 n Scores.initial Scores.initial := by
  constructor <;> intros <;> simp [Scores.initial,Nat.add_comm]

theorem restrict (g : Guard s c n D E) (hm : m ≤ n) : Guard s c m D E where
  edge h := g.edge (Nat.lt_of_lt_of_le h hm)
  read i xy h := g.read i xy (Nat.lt_of_lt_of_le h hm)

theorem transport (g : Guard s c n D E) (hs : 0 < s)
    (eq : PrefixEq s (c+1+n) E F) : Guard s c n D F where
  edge := by
    intro y h
    rw [← eq hs (by omega : c ≤ c+1+y) (by omega)]
    exact g.edge h
  read := by
    intro i x y hi xy h
    rw [← eq hi (by omega : c+1+x ≤ c+1+y) (by omega)]
    exact g.read hi xy h

private theorem shifted {a b : Nat} (pos : 0 < b) (eq : a - 1 = b) : a = b + 1 := by omega

theorem pay (g : Guard s c n D E) (uv : u < v) (vn : v < n)
    (hk : k < s) (price : j+1 ≤ D k u v) : (j+1)+1 ≤ E k (c+1+u) (c+1+v) := by
  have := g.read hk (Nat.le_of_lt uv) vn
  omega

private theorem raised (g : Guard s c n D E) (d : Valid D s n) (uv : u < v) (vn : v < n)
    {i x y : Nat} (hi : i < s) (ux : u ≤ x) (xy : x ≤ y) (yn : y < n) :
    Score.updated (E i) (c+1+u) (c+1+v) k i (c+1+x) (c+1+y) - 1 =
    Score.updated (D i) u v k i x y := by
  have un := Nat.lt_trans uv vn
  have uu := shifted ((d.layer hi).diag un) (g.read hi (Nat.le_refl _) un)
  have vv := shifted ((d.layer hi).diag vn) (g.read hi (Nat.le_refl _) vn)
  have := g.read hi ux (Nat.lt_of_le_of_lt xy yn)
  have := g.read hi xy yn
  have pos := (d.layer hi).diag un
  unfold Score.updated Score.branch
  split <;> split <;> omega

theorem copy (g : Guard s c n D E) (d : Valid D s n) (uv : u < v) (vn : v < n) :
    Guard s c (n + (v-u)) (Scores.copy D u v k j)
      (Scores.copy E (c+1+u) (c+1+v) k (j+1)) := by
  have sub : c+1+v-(c+1+u) = v-u := by omega
  have cut : ∀ y, v ≤ y → c+1+y-(v-u) = c+1+(y-(v-u)) := by intros; omega
  constructor
  · intro y hy
    simp only [Scores.copy,Score.copy,sub,if_pos (by omega : c < c+1+u)]
    split
    · exact g.edge (by omega)
    · rw [cut y (by omega)]
      exact g.edge (by omega)
  · intro i x y hi xy hy
    simp only [Scores.copy, Score.copy, Nat.add_lt_add_iff_left, sub]
    split
    · exact g.read hi xy (by omega)
    · rw [cut y (by omega)]
      split
      · exact g.read hi (by omega) (by omega)
      split
      · have r := g.raised (k := k) d uv vn hi (Nat.le_refl u)
          (by omega : u ≤ y-(v-u)) (by omega)
        have := g.read hi (by omega : x ≤ v) vn
        have := g.read hi (Nat.le_refl _) vn
        simp only [Score.seam,Score.cap]
        split <;> try split
        all_goals omega
      · rw [cut x (by omega)]
        exact g.raised d uv vn hi (by omega) (by omega) (by omega)

theorem lift (g : Guard s c n D E) (d : Valid D s n) (prep : Prepare s n D m F e) :
    ∃ G f, Prepare s (c+1+n) E (c+1+m) G f ∧ PrefixEq s c E G ∧ Guard s c m F G := by
  induction prep with
  | refl => exact ⟨E,id,.refl,fun _ _ _ => rfl,g⟩
  | @step m F e u v k j p uv vn hk price ih =>
    obtain ⟨G,f,h,pre,guard⟩ := ih
    have a := h.step (by omega : c+1+u < c+1+v) (by omega) hk (guard.pay uv vn hk price)
    rw [show c+1+m+(c+1+v-(c+1+u)) = c+1+(m+(v-u)) by omega] at a
    refine ⟨_,_,a,?_,guard.copy (p.valid d) uv vn⟩
    intro i x y hi xy hy
    exact (pre hi xy hy).trans (Score.copy_internal (by omega : y < c+1+v)).symm

/-- Copy [c,c+1+u) at row zero. All entries on the left of the
relocated guard remain, and the old guard and its tail move together. -/
theorem repeatOne (g : Guard s c n D E) (hs : 0 < s) (h : u < n) :
    ∃ G f, Prepare s (c+1+n) E (c+1+u+1+n) G f ∧
      PrefixEq s (c+1+u) E G ∧ Guard s (c+1+u) n D G := by
  have cu : c < c+1+u := by omega
  have p := Prepare.one cu (by omega : c+1+u < c+1+n) hs (g.edge h)
  rw [show c+1+n+(c+1+u-c) = c+1+u+1+n by omega] at p
  refine ⟨_,_,p,fun _ _ hy => (Score.copy_internal hy).symm,?_⟩
  have eq (i : Nat) {x y : Nat} (cx : c ≤ x) (xy : x ≤ y) :
      Scores.copy E c (c+1+u) 0 0 i (x+(c+1+u-c)) (y+(c+1+u-c)) = E i x y := by
    rw [Scores.copy, ← Price.old_of_ge cx, ← Price.old_of_ge (Nat.le_trans cx xy),
      Score.copy_old cu xy, Score.updated_above (Nat.zero_le _)]
  have move (y : Nat) : c+1+u+1+y = c+1+y+(c+1+u-c) := by omega
  constructor
  · intro y hy
    have a := eq 0 (Nat.le_refl _) (by omega : c ≤ c+1+y)
    rw [show c+(c+1+u-c) = c+1+u by omega,← move y] at a
    rw [a]
    exact g.edge hy
  · intro i x y hi xy hy
    rw [move x,move y,eq i (by omega) (by omega)]
    exact g.read hi xy hy

end Guard
end OneY.PairPTO
