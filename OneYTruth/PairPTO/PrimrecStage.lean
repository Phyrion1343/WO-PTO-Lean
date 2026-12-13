import OneYTruth.PairPTO.PrimrecSchedule
import OneY.PairPTO.SparseCode

/-!
# First-order encoding of a sparse stage

A stage is a dependent proof-carrying structure with infinite functions.
Only the initial segment of the position function and the strict upper
triangle of each price matrix are queried. We tabulate these parts and
prove that a finite update computes the next stage's stored data.
-/

namespace OneY.PairPTO.Sparse.Code

abbrev Data := Nat × List Nat × List (List (List Nat))

def tab {α : Type} (n : Nat) (f : Nat → α) : List α :=
  (List.range n).map f

def store (r n : Nat) (pos : Nat → Nat) (M : Prices) : Data :=
  (n,tab n pos,tab r fun i => tab n fun x => tab n fun y => if x < y then M i x y else 0)

def data {r : Nat} (A : Stage r) : Data := store r A.width A.pos A.M

def pos (A : Data) (i : Nat) : Nat := A.2.1.getD i 0

def price (A : Data) : Prices := fun i x y =>
  (((A.2.2.getD i []).getD x []).getD y 0)

def enabled (r : Nat) (A : Data) (k p c u : Nat) : Prop :=
  k < r ∧ p < A.1 ∧ c < A.1 ∧ u < A.1 ∧ pos A c < pos A u ∧
    pos A p + 1 ≤ price A k (pos A c) (pos A u)

instance (r : Nat) (A : Data) (k p c u : Nat) : Decidable (enabled r A k p c u) := by
  unfold enabled
  infer_instance

def insert (A : Data) (c u x : Nat) : Nat :=
  if x < A.1 then Price.old c u (pos A x) else c + (x - A.1)

def execute (r : Nat) (A : Data) (k p c u : Nat) : Data :=
  if enabled r A k p c u then
    store r (A.1 + (pos A u - pos A c)) (insert A (pos A c) (pos A u))
      (Sparse.copy (price A) (pos A c) (pos A u) k (pos A p))
  else A

variable {r i x y n : Nat} {A : Stage r}

theorem tab_get {α : Type} {f : Nat → α} {d : α} (h : i < n) :
    (tab n f).getD i d = f i := by
  unfold tab
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem tab_congr {α : Type} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    tab n f = tab n g :=
  List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem store_congr {f g : Nat → Nat} {M N : Prices}
    (pf : ∀ i, i < n → f i = g i)
    (pM : ∀ i x y, i < r → x < y → y < n → M i x y = N i x y) :
    store r n f M = store r n g N := by
  unfold store
  rw [tab_congr pf]
  refine congrArg (fun l => (n,tab n g,l)) ?_
  refine tab_congr fun i hi => tab_congr fun x _ => tab_congr fun y hy => ?_
  by_cases l : x < y
  · simp only [if_pos l, pM i x y hi l hy]
  · simp only [if_neg l]

theorem pos_data (h : i < A.width) : pos (data A) i = A.pos i := tab_get h

theorem price_data (hi : i < r) (hx : x < y) (hy : y < A.width) :
    price (data A) i x y = A.M i x y := by
  simp only [price,data,store,tab_get hi,tab_get (Nat.lt_trans hx hy),tab_get hy,if_pos hx]

theorem enabled_data (a : Source.Request) :
    enabled r (data A) a.k a.p a.c a.u ↔ A.Edge a.k a.p a.c a.u := by
  constructor
  · rintro ⟨hk,hp,hc,hu,l,pay⟩
    change a.p < A.width at hp
    change a.c < A.width at hc
    change a.u < A.width at hu
    rw [pos_data hc,pos_data hu] at l
    rw [pos_data hc,pos_data hu,pos_data hp,price_data hk l (A.slot hu)] at pay
    exact ⟨hk,hp,⟨hc,hu,l⟩,pay⟩
  · rintro ⟨hk,hp,⟨hc,hu,l⟩,pay⟩
    refine ⟨hk,hp,hc,hu,?_,?_⟩
    · rw [pos_data hc,pos_data hu]
      exact l
    · rw [pos_data hc,pos_data hu,pos_data hp,price_data hk l (A.slot hu)]
      exact pay

theorem copy_data {c u k p : Nat} (hcu : c < u) (hu : u < A.width)
    (hi : i < r) (hxy : x < y) (hy : y < A.width+(u-c)) :
    Sparse.copy (price (data A)) c u k p i x y = Sparse.copy A.M c u k p i x y := by
  unfold Sparse.copy
  by_cases hyu : y < u
  · rw [if_pos hyu,if_pos hyu,price_data hi hxy (Nat.lt_trans hyu hu)]
  rw [if_neg hyu,if_neg hyu]
  congr 1
  · split
    · next h =>
      have b : (if x < c then x else x-(u-c)) < y-(u-c) := by split <;> omega
      rw [price_data hi b (by omega : y-(u-c) < A.width)]
    · rfl
  · split
    · next h => rw [price_data hi h.2 hu]
    · rfl

theorem execute_data (a : Source.Request) :
    execute r (data A) a.k a.p a.c a.u = data (A.next a) := by
  unfold execute Stage.next
  by_cases e : A.Edge a.k a.p a.c a.u
  · have hp := e.2.1
    have hc := e.2.2.1.1
    have hu := e.2.2.1.2.1
    have l := e.2.2.1.2.2
    rw [if_pos ((enabled_data a).mpr e),dif_pos e,pos_data hc,pos_data hu,pos_data hp]
    change store r (A.width + (A.pos a.u - A.pos a.c)) _ _ =
      store r (A.width + (A.pos a.u - A.pos a.c)) (A.skeleton.newPos a)
        (Sparse.copy A.M (A.pos a.c) (A.pos a.u) a.k (A.pos a.p))
    apply store_congr
    · intro i _
      change (if i < A.width then Price.old (A.pos a.c) (A.pos a.u) (pos (data A) i)
        else A.pos a.c + (i - A.width)) =
        if i < A.width then Price.old (A.pos a.c) (A.pos a.u) (A.pos i)
          else A.pos a.c + (i-A.width)
      split
      · next h => rw [pos_data h]
      · rfl
    · exact fun _ _ _ hi hxy hy => copy_data l (A.slot hu) hi hxy hy
  · rw [if_neg (fun h => e ((enabled_data a).mp h)),dif_neg e]

end OneY.PairPTO.Sparse.Code
