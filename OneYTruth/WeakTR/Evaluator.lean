import OneYTruth.WeakTR.Fill

/-! Assembly of all copied layers. The finite evaluator agrees with actual expansion at every input. -/
namespace OneY.WeakTR.Chart
open OneY.Numeric OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Sparse.Code (tab tab_get tab_congr primrec_tab)
open YesMetaZFC.BMS (greatestBelow? ancestorChain)
variable {α : Type} [Primcodable α]

open Plate
def plate (v : List ℕ) (z : Address) (k : ℕ) : Plate := (v.length-1,k,z,layer v k)

def width (v : List ℕ) (z : Address) (n : ℕ) :=
  v.length-1+n*(v.length-1-z.2.2)

def upper (v : List ℕ) (z : Address) (n : ℕ) :=
  let u := plate v z z.1
  bottom u (tab (width v z n) (apex u))

def descend (v : List ℕ) (z : Address) (q : ℕ) (a : List ℕ) :=
  (List.range q).foldr (fun k t => bottom (plate v z k) t) a

def compute (v : List ℕ) (n : ℕ) : List ℕ :=
  if v = [] then [] else
    (search v (v.length-1)).casesOn (v.take (v.length-1))
      fun z => descend v z z.1 (upper v z n)

variable {t : ZeroY.Expr} {K d y : ℕ} (h : Hit t K d y)

abbrev coord (h : Hit t K d y) : CopyCoordinates.Context :=
  ⟨y,t.values.length-1,(rows (layers (word t) K).row d).forest.parent_left h.1⟩

theorem valid (k : ℕ) :
    Input (plate t.values (K,d,y) k) (layers (word t) k).row (coord h) := by
  refine ⟨?_,rfl,rfl⟩
  have a : (coord h).x + 1 = t.values.length := by
    have l := (coord h).root_lt_last
    change y < t.values.length-1 at l
    change t.values.length-1+1 = _
    omega
  rw [a]
  exact layer_ok t k

include h
theorem upper_eq (n : ℕ) :
    upper t.values (K,d,y) n =
      tab (width t.values (K,d,y) n) (lowerTowerValues (word t) h K) := by
  let D := badAtTerminalContext (word t) h
  have m := (valid h K).terminal rfl D rfl (layers (word t) K).positive rfl rfl
  have a := (valid h K).apex_eq D.ordinaryContext rfl
  unfold upper
  dsimp only
  rw [bottom_eq m,lowerTowerValues_active,funext a]
  rfl

theorem down (k : ℕ) (l : k ≤ K) (w : ℕ) :
    descend t.values (K,d,y) k (tab w (lowerTowerValues (word t) h k)) =
      tab w (lowerTowerValues (word t) h 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have m := (valid h k).lower l (badAtLowerContext (word t) h l) rfl
      (layers (word t) k).positive rfl
    rw [descend,List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,bottom_eq m,
      ← lowerTowerValues_succ (word t) h l]
    exact ih (Nat.le_of_lt l)

theorem output_eq (n : ℕ) :
    tab (width t.values (K,d,y) n) (lowerTowerValues (word t) h 0) = (expand t n).values := by
  apply List.ext_getElem?
  intro x
  by_cases g : x < width t.values (K,d,y) n
  · rw [h.cell n g,tab,List.getElem?_map,List.getElem?_range g,Option.map_some]
  rw [List.getElem?_eq_none (by simpa [tab] using le_of_not_gt g),
    List.getElem?_eq_none (by rw [h.width]; exact le_of_not_gt g)]

omit h in
theorem compute_eq (t : ZeroY.Expr) (n : ℕ) : compute t.values n = (expand t n).values := by
  rw [compute]
  split
  · rename_i e
    rw [show t = ZeroY.Expr.empty from ZeroY.Expr.ext e]
    rfl
  rename_i e
  have a : t.values.length-1 < t.values.length := by
    have := List.length_pos_iff.mpr e
    omega
  rw [search_eq t a]
  cases u : findBadRoot t.values t.legal (t.values.length-1) with
  | none => exact (expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp u)).symm
  | some z =>
    obtain ⟨k,r,p⟩ := z
    have b : Hit t k r p := (findBadRoot_sound _ _ _ u).2
    change descend t.values (k,r,p) k (upper t.values (k,r,p) n) = _
    rw [upper_eq b,down b k le_rfl,output_eq b]

#print axioms compute_eq

end OneY.WeakTR.Chart
