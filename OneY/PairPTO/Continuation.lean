import OneY.PairPTO.SparseEmbedding

/-!
# The continuation game with arbitrary finite side histories

All previously born names are retained. An actual request can omit
columns or positive atoms: the injection into the complete update selects
the desired subdiagram. It is enough to bound this more liberal relation,
which also permits deleting old facts. A principal move must select a new
point of the block born at the current mark.
-/
namespace OneY.PairPTO.Q
open Sparse

structure Board (r : Nat) where
  size : Nat
  M : Prices
  valid : ∀ {i x y}, i < r → x < y → y < size → M i x y ≤ x + 1
  mark : Nat
  inside : mark < size

variable {r : Nat} {S T V : Board r}

structure Action (S T : Board r) where
  c : Nat
  u : Nat
  k : Nat
  θ : Nat
  cu : c < u
  last : u < S.size
  layer : k < r
  control : θ + 1 ≤ S.M k c u
  place : Nat → Nat
  keep : Nat → Nat
  bounded : ∀ {x}, x < T.size → place x < S.size + (u-c)
  inc : ∀ {x y}, x < y → y < T.size → place x < place y
  kept : ∀ {x}, x < S.size → keep x < T.size
  names : ∀ {x}, x < S.size → place (keep x) = Price.old c u x
  facts : ∀ {i p x y}, i < r → x < y → y < T.size → p+1 ≤ T.M i x y →
    place p + 1 ≤ Sparse.copy S.M c u k θ i (place x) (place y)

def Side (S T : Board r) : Prop :=
  ∃ a : Action S T, T.mark = a.keep S.mark

def Main (S T : Board r) : Prop :=
  ∃ a : Action S T, a.c = S.mark ∧ a.c ≤ a.place T.mark ∧ a.place T.mark < a.u

inductive History (S : Board r) : Board r → Prop where
  | refl : History S S
  | tail {A B : Board r} : History S A → Side A B → History S B

def Turn (T S : Board r) : Prop :=
  ∃ V, History S V ∧ Main V T

variable {X : Type} {L : X → X → Prop} (W : Pair r L)
  (tr : ∀ {a b c}, L a b → L b c → L a c) {x : X}

def AtMark (S : Board r) (x : X) : Prop := ∃ f, Maps W S.size S.M f ∧ f S.mark = x

include tr in
theorem extend (a : Action S T) {f : Nat → X} (h : Maps W S.size S.M f) :
    ∃ g, Maps W T.size T.M g ∧
      (∀ i, i < S.size → g (a.keep i) = f i) ∧
      (∀ i, i < T.size → a.place i < a.u → L (g i) (f a.c)) := by
  obtain ⟨v,hv,old⟩ := h.extend tr S.valid a.cu a.last a.layer a.control
  refine ⟨v ∘ a.place,⟨fun l b => hv.ordered (a.inc l b) (a.bounded b),
    fun hi l b e => hv.positive hi (a.inc l b) (a.bounded b) (a.facts hi l b e)⟩,?_,?_⟩
  · intro i hi
    rw [Function.comp_apply, a.names hi, old]
  · intro i _ hit
    have e := old a.c
    rw [Price.old_cut a.cu] at e
    rw [← e]
    exact hv.ordered hit (Nat.lt_of_lt_of_le a.last (Nat.le_add_right _ _))

include tr in
theorem sides (h : AtMark W S x) (steps : History S V) : AtMark W V x := by
  induction steps with
  | refl => exact h
  | @tail A B _ last ih =>
    obtain ⟨a,eq⟩ := last
    obtain ⟨f,hf,hx⟩ := ih
    obtain ⟨g,hg,keep,_⟩ := extend W tr a hf
    exact ⟨g,hg,by rw [eq,keep _ A.inside,hx]⟩

include tr in
theorem turn_down (h : AtMark W S x) (t : Turn T S) : ∃ y, L y x ∧ AtMark W T y := by
  obtain ⟨V,steps,a,cut,_,lt⟩ := t
  obtain ⟨f,hf,hx⟩ := sides W tr h steps
  obtain ⟨g,hg,_,decr⟩ := extend W tr a hf
  refine ⟨g T.mark,?_,g,hg,rfl⟩
  rw [← hx,← cut]
  exact decr _ T.inside lt

include tr in
theorem accessible (wf : WellFounded L) (h : AtMark W S x) : Acc Turn S := by
  induction x using wf.induction generalizing S with
  | h x ih =>
    constructor
    intro T step
    obtain ⟨y,lt,hy⟩ := turn_down W tr h step
    exact ih y lt hy

end OneY.PairPTO.Q
