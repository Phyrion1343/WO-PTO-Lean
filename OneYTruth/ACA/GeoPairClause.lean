import OneYTruth.ACA.GeoSequence

/-!
# The finite reflection pair in a fixed seven-symbol signature

0 and 1 are the proposed witness order and its positive rooted atoms.
2 is the numerical order, 3 and 4 are unpairing graphs, 5 is the unary
graph for sequence lookup on a paired argument, 6 tests the layer bound.
The reflection clause requests *all* positive internal and admissible
endpoint facts on the given labelled list. A finite graph request can
forget any of the resulting facts. The converse uses finite enumeration.
-/
namespace OneY.PairPTO.ACA.PairClause
open Fml Transfer

def voc {N : Type} (L E O A B U K : N → N → Prop) : Nat → N → N → Prop
  | 0 => L
  | 1 => E
  | 2 => O
  | 3 => A
  | 4 => B
  | 5 => U
  | 6 => K
  | _ => fun _ _ => False

def paired (x y z : Nat) : Fml := (rel 3 z x).and (rel 4 z y)

/-- Variables below 20 are available as arguments. -/
def edge (k p x y : Nat) : Fml :=
  .ex 20 (.ex 21 ((paired k p 20).and ((paired x y 21).and (rel 1 20 21))))

def slot (f i x : Nat) : Fml := .ex 20 ((paired f i 20).and (rel 5 20 x))

def linear : Fml :=
  (all' 0 (rel 0 0 0).neg).and
    ((all' 0 (all' 1 (all' 2 (arr (rel 0 0 1) (arr (rel 0 1 2) (rel 0 0 2)))))).and
      (all' 0 (all' 1 (alt (rel 0 0 1) (alt (.eq 0 1) (rel 0 1 0))))))

def seed : Fml := .ex 0 (.ex 1 ((rel 0 0 1).and
  (all' 2 (arr (rel 6 2 2) (edge 2 0 0 1)))))

def shape : Fml :=
  all' 0 (all' 1 (all' 2 (all' 3 (arr (edge 0 1 2 3)
    ((rel 6 0 0).and ((alt (.eq 1 2) (rel 0 1 2)).and (rel 0 2 3)))))))

def weaken : Fml :=
  all' 0 (all' 1 (all' 2 (all' 3 (all' 4
    (arr (rel 0 1 2) (arr (edge 0 2 3 4) (edge 0 1 3 4)))))))

/- Variables 0 to 7 stand for length, cut, controlling layer, threshold,
upper endpoint, input tuple, value at cut and output tuple. -/
def ordered (f : Nat) : Fml :=
  all' 8 (all' 9 (arr (rel 2 8 9) (arr (rel 2 9 0)
    (.ex 10 ((slot f 8 10).and (.ex 11 ((slot f 9 11).and (rel 0 10 11))))))))

def below (f z : Nat) : Fml :=
  all' 8 (arr (rel 2 8 0) (.ex 9 ((slot f 8 9).and (rel 0 9 z))))

def fixed : Fml :=
  all' 8 (arr (rel 2 8 1) (.ex 9 ((slot 5 8 9).and (slot 7 8 9))))

/- Internal facts with i ≤ x < y < n. -/
def inside : Fml :=
  all' 8 (all' 9 (all' 10 (all' 11 (arr (rel 2 10 9).neg
    (arr (rel 2 10 11) (arr (rel 2 11 0)
      (.ex 12 ((slot 5 9 12).and
      (.ex 13 ((slot 5 10 13).and
      (.ex 14 ((slot 5 11 14).and (arr (edge 8 12 13 14)
      (.ex 15 ((slot 7 9 15).and
      (.ex 16 ((slot 7 10 16).and
      (.ex 17 ((slot 7 11 17).and (edge 8 15 16 17))))))))))))))))))))

/- Admissible endpoint templates at i ≤ x < n. -/
def top : Fml :=
  let adm := alt (rel 2 8 2) ((eq 8 2).and ((rel 2 9 1).and (rel 0 12 3)))
  all' 8 (all' 9 (all' 10 (arr (rel 2 10 9).neg (arr (rel 2 10 0)
    (.ex 12 ((slot 5 9 12).and
    (.ex 13 ((slot 5 10 13).and (arr adm (arr (edge 8 12 13 4)
    (.ex 15 ((slot 7 9 15).and
    (.ex 16 ((slot 7 10 16).and (edge 8 15 16 6)))))))))))))))

def reflect : Fml :=
  let give := Fml.ex 7 ((ordered 7).and (fixed.and ((below 7 6).and (inside.and top))))
  all' 0 (all' 1 (all' 2 (all' 3 (all' 4 (all' 5 (all' 6
    (arr (rel 2 1 0) (arr (slot 5 1 6) (arr (ordered 5) (arr (below 5 4)
      (arr (edge 2 3 6 4) give)))))))))))

def body : Fml := linear.and (seed.and (shape.and (weaken.and reflect)))

theorem pure : body.Pure := by
  simp [body, linear, seed, shape, weaken, reflect, ordered, fixed, below, inside, top,
    all', arr, alt, edge, slot, paired, Fml.Pure]

/-- Change only the relation indices. Number binders are untouched. -/
def number (j : Nat → Nat) : Fml → Fml
  | .eq x y => .eq x y
  | .rel r x y => .rel (j r) x y
  | .pred x => .pred x
  | .neg p => .neg (number j p)
  | .and p q => .and (number j p) (number j q)
  | .ex x p => .ex x (number j p)

theorem number_pure (j : Nat → Nat) (f : Fml) : (number j f).Pure ↔ f.Pure := by
  induction f with
  | eq | pred | rel => rfl
  | neg _ ih | ex _ _ ih => exact ih
  | and _ _ ih jh => exact and_congr ih jh

theorem number_real {N : Type} (W : Nat → N → N → Prop) (P : N → Prop)
    (j : Nat → Nat) (f : Fml) (ρ : Nat → N) :
    (number j f).Real W P ρ ↔ f.Real (W ∘ j) P ρ := by
  induction f generalizing ρ with
  | eq | pred | rel => rfl
  | neg _ ih => exact not_congr (ih _)
  | ex _ _ ih => exact exists_congr fun _ => ih _
  | and _ _ ih jh => exact and_congr (ih _) (jh _)

end OneY.PairPTO.ACA.PairClause
