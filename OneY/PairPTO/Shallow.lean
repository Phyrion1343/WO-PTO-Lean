import OneY.PairPTO.Power

/-! The active layer of every descendant of (1,s+2)[N] is strictly below s. -/
namespace OneY.PairPTO.Native
open Numeric RootGeometry

def Shallow (s : Nat) (t : ZeroY.Expr) : Prop :=
  ∀ {i y}, s ≤ i → y < t.values.length → (level (word t) i).height y = 0

variable {s i x k c j : Nat} {t : ZeroY.Expr}

theorem Shallow.bound (a : Shallow s t) (hx : x < t.values.length)
    (b : BadAt (word t) k j x c) : k < s := by
  apply Nat.lt_of_not_ge
  intro h
  have pos : j < (level (word t) k).height x :=
    (level (word t) k).parent_source b.1
  rw [a h hx] at pos
  omega

private theorem high (a : RootedRow) (b : BadAt a k j x c) (hi : k < i)
    (z : ∀ y, y < x → (level a i).height y = 0) (w : Nat) :
    (expandedMountain a b i).height w = 0 := by
  let C : OrdinaryCopy.Context :=
    ⟨level a i, ⟨c,x,(rows (layers a k).row j).forest.parent_left b.1⟩⟩
  rw [expandedMountain_above _ b hi]
  exact z (C.source0 w) (C.source0_bounds w)

theorem power_shallow (s N : Nat) : Shallow s (power s N) := by
  intro i y hi hy
  refine (expandValues_height_of_badRoot _ _ N (seed_root s) i hy).trans ?_
  have base : (level (word (.seed (s+1))) i).height 0 = 0 :=
    TowerReconstruction.height_zero _
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · let C := badAtTerminalContext (word (.seed (s+1))) (seed_bad s)
    change (expandedMountain (word (.seed (s+1))) (seed_bad s) s).height y = 0
    simp only [expandedMountain, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
    change C.height y = 0
    have b : C.coordinates.source y ≤ 1 := (C.coordinates.source_bounds _).2
    have g : 0 < C.coordinates.source y := (C.coordinates.source_bounds _).1
    have e : C.coordinates.source y = C.coordinates.x := by change _ = 1; omega
    rw [TerminalCopy.Context.height, if_pos e]
    split
    · next h =>
      change y < 1 at h
      rw [show y = 0 by omega]
      exact base
    · exact base
  · exact high _ (seed_bad s) lt (fun w hw => by rw [show w = 0 by omega]; exact base) y

theorem Shallow.expand (a : Shallow s t) (N : Nat) : Shallow s (Numeric.expand t N) := by
  intro i y hi hy
  cases e : findBadRoot t.values t.legal (t.values.length - 1) with
  | none =>
    have len : (Numeric.expand t N).values = t.values.take (t.values.length-1) :=
      expandValues_of_no_parent _ _ N ((findBadRoot_none_iff _ _ _).mp e)
    have h := hy
    rw [len,List.length_take] at h
    have pre : (word (Numeric.expand t N)).row.AgreesBelow (word t).row (t.values.length-1) :=
      word_agrees (fun v hv => by rw [len,List.getElem?_take_of_lt hv])
    exact ((layers_agree_below _ _ pre i).height (by omega : y < t.values.length-1)).trans
      (a hi (by omega))
  | some z =>
    have b := (findBadRoot_sound _ _ _ e).2
    have pos := (rows (layers (word t) z.layer).row z.row).forest.parent_left b.1
    have ki := Nat.lt_of_lt_of_le (a.bound (by omega) b) hi
    exact (expandValues_height_of_badRoot _ _ N e i hy).trans
      (high _ b ki (fun _ h => a hi (by omega)) y)

end OneY.PairPTO.Native
