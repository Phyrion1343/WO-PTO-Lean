import OneYTruth.OmegaPTO.StaticVertical

/-! A static band and the K moving coordinates. The static band is read
on either endpoint of the numerical parent relation. It is never read
from the highest scale root. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

universe u
variable {F : Frame} {K : Nat} {X : Type u} [LinearOrder X]

abbrev Supported (F : Frame) (K : Nat) :=
  ∀ w : F.Node, ∀ i, K < i → Row.coeff (F.height w) i = 0

def band (K : Nat) (e : RealStoredEdge F) : Nat := Row.coeff (F.height e.lower) K

def tail (h : F.Ordered) (K : Nat) (e : RealStoredEdge F) : Keys.Template K F.width :=
  fun i => e.keyTemplate h K i.succ

theorem tail_succ (h : F.Ordered) (D : Nat) (e : RealStoredEdge F) :
    tail h (D+1) e = e.keyTemplate h D := by
  funext i
  simp [tail,RealStoredEdge.keyTemplate]

theorem tail_bound (h : F.Ordered) (e : RealStoredEdge F) {i : Fin K} {c : Fin F.width}
    (m : tail h K e i = some c) : c.val ≤ e.parent.1.val ∧ c.val < e.lower.1.val :=
  e.keyTemplate_column_bound h m

theorem tail_sorted (h : F.Ordered) (e : RealStoredEdge F) (labels : Fin F.width → X)
    (ord : StrictMono labels) : Monotone (fun i => Keys.eval (tail h K e) labels i) := by
  intro i j le
  have ij : i.val ≤ j.val := le
  simp only [Keys.eval,Pi.toLex_apply,tail,RealStoredEdge.keyTemplate,Fin.val_succ]
  split_ifs with a b
  · exact WithTop.coe_le_coe.mpr (ord.monotone
      (show (scaleRoot h (K - (i.val+1)) e.parent).1 ≤
        (scaleRoot h (K - (j.val+1)) e.parent).1 from
        scaleRoot_scale_antitone h (by omega) _))
  · exact le_top
  · omega
  · exact le_rfl

theorem band_parent (h : F.RawRowGeometry) (s : Supported F K) (e : RealStoredEdge F) :
    band K e = Row.coeff (F.height e.parent) K :=
  Row.jump_le_iff.mp (e.degree_le h (s e.upper)) _ le_rfl

theorem supported_jump (s : Supported F K) (a b : F.Node) :
    Row.jump (F.height a) (F.height b) ≤ K + 1 :=
  Row.jump_le_iff.mpr fun i hi => (s a i hi).trans (s b i hi).symm

theorem band_jump (s : Supported F K) (e f : RealStoredEdge F)
    (b : band K e = band K f) : Row.jump (F.height e.lower) (F.height f.lower) ≤ K := by
  apply Row.jump_le_iff.mpr
  intro i hi
  rcases eq_or_lt_of_le hi with rfl | l
  · exact b
  · exact (s _ _ l).trans (s _ _ l).symm

omit [LinearOrder X] in
theorem eval_tail (h : F.Ordered) (e : RealStoredEdge F) (D : Nat) (labels : Fin F.width → X) :
    Keys.eval (tail h (D+1) e) labels =
      Keys.truncate (fun i : Fin (D + 1) => labels (scaleRoot h (D - i.val) e.lower).1)
        (D + 1 - e.degree) := by
  rw [tail_succ]
  funext i
  simp only [Keys.truncate,Keys.eval,RealStoredEdge.keyTemplate,Pi.toLex_apply]
  have hIff : e.degree ≤ D - i.val ↔ i.val < D + 1 - e.degree := by
    have := i.isLt
    omega
  by_cases a : e.degree ≤ D - i.val
  · simp only [if_pos a,if_pos (hIff.mp a),scaleRoot_eq_of_raw h e.parent_eq a]
  · simp only [if_neg a,if_neg (mt hIff.mpr a)]

private theorem height_le (h : F.Ordered) {a b : F.Node}
    (hc : a.1 = b.1) (hi : a.2.val ≤ b.2.val) : F.height a ≤ F.height b := by
  rcases a with ⟨c,i⟩
  rcases b with ⟨d,j⟩
  dsimp only at hc hi
  subst d
  exact (h.rows_strict c).monotone hi

theorem strict (h : F.Normal) (s : Supported F K) (e f : RealStoredEdge F)
    (col : e.lower.1 = f.lower.1) (idx : e.lower.2.val < f.lower.2.val)
    (labels : Fin F.width → X) (ord : StrictMono labels) :
    band K e < band K f ∨ (band K e = band K f ∧
      Keys.eval (tail h.toOrdered K e) labels < Keys.eval (tail h.toOrdered K f) labels) := by
  have up := upper_spec e.upper_eq
  have l := height_le h.toOrdered (a := e.lower) (b := e.upper) up.1.symm (by omega)
  have r := height_le h.toOrdered (a := e.upper) (b := f.lower) (up.1.trans col) (by omega)
  have le : band K e ≤ band K f :=
    Row.coeff_le_of_le_of_jump_le (l.trans r) (supported_jump s _ _)
  rcases lt_or_eq_of_le le with lt | eq
  · exact .inl lt
  have j := Row.jump_le_between l r
    (le_refl (Row.jump (F.height e.lower) (F.height f.lower)))
  have v := e.degree_from_vertical_jump h.rawRowGeometry
  have scale : e.degree < Row.jump (F.height e.lower) (F.height f.lower) := by omega
  have b := band_jump s e f eq
  refine .inr ⟨eq,?_⟩
  cases K with
  | zero => omega
  | succ D =>
    have a := vertical h e.lower_real col idx b e.degree scale
    rw [eval_tail,eval_tail]
    exact rootPrefix_lt_arbitrary_truncate h.toOrdered labels ord a _

end OmegaY.PTO

#print axioms OmegaY.PTO.strict
#print axioms OmegaY.PTO.tail_sorted
