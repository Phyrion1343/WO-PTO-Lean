import OneY.PairPTO.Payment
import OneY.PairPTO.FuelStep

namespace OneY.PairPTO.Native
open Numeric
variable {s n c u x k j i p y : Nat} {a : RootedRow} {t : ZeroY.Expr} {f : Nat → Nat}

private theorem take_score (len : t.values.length = x+1)
    (h : BadAt (word t) k j x c)
    (root : findBadRoot t.values t.legal x = some ⟨k,j,c⟩)
    (hy : y < x+(x-c)) :
    scores (word (expand t 1)) i p y = score (expandedMountain (word t) h i) p y := by
  have last : x = t.values.length - 1 := by omega
  subst x
  have bound : y < (expandValues t.values t.legal 1).length := by
    rw [expandValues_of_badRoot _ _ _ root,reconstructedValues_length,Nat.one_mul]
    exact hy
  by_cases eq : p = y
  · subst p
    rw [scores, score_diag, score_diag]
    exact congrArg Nat.succ (expandValues_height_of_badRoot _ _ 1 root i bound)
  apply score_ext
  intro q
  rw [scores, score_iff _ eq, score_iff _ eq]
  exact ParentForest.ancestor_prefix_iff _ _ _ (fun _ b =>
    expandValues_parent_of_badRoot _ _ 1 root i q b) bound

private theorem old_map (inc : ∀ {v w}, v < w → w < n → f v < f w)
    (cu : c < u) (hu : u < n) :
    move f c u x (Price.old c u p) = Price.old (f c) x (f p) := by
  by_cases h : p < c
  · rw [Price.old_of_lt h, Price.old_of_lt (inc h (Nat.lt_trans cu hu))]
    exact if_pos (Nat.lt_trans h cu)
  rw [Price.old_of_ge (Nat.le_of_not_gt h)]
  simp only [move,if_neg (show ¬ p+(u-c)<u by omega),Nat.add_sub_cancel]

private theorem move_inc (inc : ∀ {v w}, v < w → w < n → f v < f w)
    (inside : ∀ {v}, v < n → f v < x) (cu : c < u) (hu : u < n)
    (lt : p < y) (yn : y < n+(u-c)) :
    move f c u x p < move f c u x y := by
  by_cases yu : y < u
  · simp only [move,if_pos yu,if_pos (Nat.lt_trans lt yu)]
    exact inc lt (Nat.lt_trans yu hu)
  have yn' : y - (u-c) < n := by omega
  have cy := Scale.monotone inc (show c ≤ y-(u-c) by omega) yn'
  unfold move
  rw [if_neg yu,Price.old_of_ge cy]
  split
  · next pu => have := inside (Nat.lt_trans pu hu); omega
  · rw [← Price.old_of_ge cy (u := x)]
    exact Price.old_strict (inc (by omega) yn')

/-- Real payment on any allowed internal endpoint. The selected old
columns use the last complete copy. The new batch uses the first one. -/
theorem transition (inc : ∀ {v w}, v < w → w < n → f v < f w)
    (inside : ∀ {v}, v < n → f v < x) (hcu : c < u) (hu : u < n)
    (len : t.values.length = x+1) (h : Payment a (word t) (f u) x k j (f c))
    (root : findBadRoot t.values t.legal x = some ⟨k,j,f c⟩) :
    Scale.Transition s n c u k j (scores a) (scores (word (expand t 1))) f (move f c u x) := by
  have cu := inc hcu hu
  have ux := inside hu
  have bound : ∀ {y}, y < n → Price.old (f c) x (f y) < x+(x-f c) := by
    intro y hy
    exact Price.old_lt (inside hy)
  refine ⟨fun lt hy => move_inc inc inside hcu hu lt hy,?_,?_,?_⟩
  · intro i p y _ py yu
    have yx := inside (Nat.lt_trans yu hu)
    simp only [move,if_pos yu,if_pos (Nat.lt_of_le_of_lt py yu)]
    have pre : (word (expand t 1)).row.AgreesBelow (word t).row x := by
      apply word_agrees
      intro v hv
      exact expandValues_prefix _ _ _ (by omega)
    exact (score_agrees pre yx i).trans (score_agrees h.pre yx i).symm
  · intro i p y _ py hy
    rw [old_map inc hcu hu,old_map inc hcu hu,take_score len h.bad root (bound hy)]
    exact h.old cu ux (Scale.monotone inc py hy) (inside hy)
  · intro i p y _ cp pu cy hy
    rw [old_map inc hcu hu,take_score len h.bad root (bound hy)]
    rw [show move f c u x p = f p from if_pos pu]
    exact h.cross (Scale.monotone inc cp (Nat.lt_trans pu hu)) (inc pu hu) ux
      (Scale.monotone inc cy hy) (inside hy)

end OneY.PairPTO.Native
#print axioms OneY.PairPTO.Native.transition
