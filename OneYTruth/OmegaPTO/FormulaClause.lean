import OneYTruth.ACA.GeoPairSemantics

/-! First-order matrix of the ordered K-tuple reflection sentence.
Numerals K and r are supplied as external symbols. The six basic slots
are the proposed order, the positive relation, arithmetic order, left,
right and finite-sequence lookup. Slots 6, 7, 8 and 9 are the graphs
of r, K, zero and successor. Every coordinate is a lookup result, with
0 for infinity and successor for a finite value. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Fml Transfer
open PairClause (paired edge ordered fixed)

def read (f i x : Nat) : Fml := .ex 27 ((paired f i 27).and (rel 5 27 x))
def bound (j x : Nat) : Fml := .ex 28 ((rel j x 28).and (rel 2 x 28))
def zero (x : Nat) := rel 8 x x
def coe (x y : Nat) := rel 9 x y

def clt (x y : Nat) : Fml :=
  .ex 24 ((coe 24 x).and (alt (zero y) (.ex 25 ((coe 25 y).and (rel 0 24 25)))))

def within (x a : Nat) : Fml :=
  alt (zero x) (.ex 24 ((coe 24 x).and (alt (.eq 24 a) (rel 0 24 a))))

def same (p q i : Nat) : Fml := .ex 22 ((read p i 22).and (read q i 22))

def before (p q i j : Nat) : Fml :=
  .ex 22 (.ex 23 ((read p i 22).and ((read q j 23).and (clt 22 23))))

def earlier (p q : Nat) : Fml :=
  .ex 20 ((bound 7 20).and ((before p q 20 20).and
    (all' 21 (arr (rel 2 21 20) (same p q 21)))))

def equal (p q : Nat) : Fml :=
  all' 20 (arr (bound 7 20) (same p q 20))

def fits (q x : Nat) : Fml :=
  all' 20 (arr (bound 7 20)
    ((.ex 22 ((read q 20 22).and (within 22 x)) : Fml).and
      (all' 21 (arr (rel 2 21 20) (before q q 20 21).neg))))

def high (q : Nat) : Fml :=
  all' 20 (arr (bound 7 20) (.ex 22 ((read q 20 22).and (zero 22))))

def carry (s t : Nat) : Fml :=
  alt ((zero s).and (zero t)) (.ex 24 (.ex 25 (.ex 26
    ((rel 2 24 0).and ((read 5 24 25).and ((read 7 24 26).and
      ((coe 25 s).and (coe 26 t))))))))

def move (p q : Nat) : Fml :=
  all' 20 (arr (bound 7 20) (.ex 22 (.ex 23 ((read p 20 22).and
    ((read q 20 23).and (carry 22 23))))))

def seed : Fml :=
  .ex 0 (.ex 1 (.ex 2 ((rel 0 0 1).and ((high 2).and
    (all' 3 (arr (bound 6 3) (edge 3 2 0 1)))))))

def shape : Fml :=
  all' 0 (all' 1 (all' 2 (all' 3 (arr (edge 0 1 2 3)
    ((bound 6 0).and ((fits 1 2).and (rel 0 2 3)))))))

def weaken : Fml :=
  all' 0 (all' 1 (all' 2 (all' 3 (all' 4
    (arr (fits 1 3) (arr (alt (earlier 1 2) (equal 1 2))
      (arr (edge 0 2 3 4) (edge 0 1 3 4))))))))

/-- Variables 0–7 retain their original meaning in PairClause. In a
template comparison 8 = band, 9/10 = pair of key codes, 11 = parent
index, 12 = child index. Indices need not be given in order. -/
def inside : Fml :=
  all' 8 (all' 9 (all' 10 (all' 11 (all' 12
    (arr (rel 2 11 0) (arr (rel 2 12 0) (arr (move 9 10)
      (.ex 13 ((read 5 11 13).and
      (.ex 14 ((read 5 12 14).and (arr (edge 8 9 13 14)
      (.ex 15 ((read 7 11 15).and
      (.ex 16 ((read 7 12 16).and (edge 8 10 15 16)))))))))))))))))

def endpoint : Fml :=
  let adm := alt (rel 2 8 2) ((eq 8 2).and (earlier 9 3))
  all' 8 (all' 9 (all' 10 (all' 11 (arr (rel 2 11 0) (arr (move 9 10)
    (arr adm (.ex 13 ((read 5 11 13).and (arr (edge 8 9 13 4)
    (.ex 15 ((read 7 11 15).and (edge 8 10 15 6))))))))))))

def reflect : Fml :=
  let give := Fml.ex 7 ((ordered 7).and (fixed.and
    ((PairClause.below 7 6).and (inside.and endpoint))))
  all' 0 (all' 1 (all' 2 (all' 3 (all' 4 (all' 5 (all' 6
    (arr (rel 2 1 0) (arr (read 5 1 6) (arr (ordered 5) (arr (PairClause.below 5 4)
      (arr (edge 2 3 6 4) give)))))))))))

def body := PairClause.linear.and (seed.and (shape.and (weaken.and reflect)))

def safe (scope : List Nat) : Fml → Bool
  | .eq x y => scope.contains x && scope.contains y
  | .rel i x y => decide (i < 10 ∧ x < 30 ∧ y < 30) && scope.contains x && scope.contains y
  | .pred _ => false
  | .neg p => safe scope p
  | .and p q => safe scope p && safe scope q
  | .ex x p => safe (x :: scope) p

theorem pure_safe {scope : List Nat} {p : Fml} (h : safe scope p = true) : p.Pure := by
  induction p generalizing scope with
  | eq | rel => trivial
  | pred => contradiction
  | neg _ ih => exact ih h
  | and _ _ ih jh =>
    rw [safe,Bool.and_eq_true] at h
    exact ⟨ih h.1,jh h.2⟩
  | ex _ _ ih => exact ih h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem safe_body : safe [] body = true := by decide +kernel

theorem pure : body.Pure := pure_safe safe_body

end OmegaY.PTO.Sentence

#print axioms OmegaY.PTO.Sentence.safe_body
