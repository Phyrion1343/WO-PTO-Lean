import OneYTruth.ACA.GeoPairSemantics

/-! The static level relation occupies slot six. The first two symbols
denote the new order and its positive graph. Only the first m levels
by numerical name are requested at one time. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO.ACA Fml Transfer
open PairClause (paired slot ordered fixed)

def edge (q x y : Nat) : Fml := .ex 20 ((paired x y 20).and (rel 1 q 20))

def seed : Fml := .ex 0 (.ex 1 ((rel 0 0 1).and (all' 2 (edge 2 0 1))))

def shape : Fml := all' 0 (all' 1 (all' 2 (arr (edge 0 1 2) (rel 0 1 2))))

def weaken : Fml := all' 0 (all' 1 (all' 2 (all' 3
  (arr (rel 6 0 1) (arr (edge 1 2 3) (edge 0 2 3))))))

def path : Fml := all' 0 (all' 1 (all' 2 (all' 3
  (arr (edge 0 1 2) (arr (edge 0 2 3) (edge 0 1 3))))))

/- Variables 0..7 are length, cut, level bound, payment level, endpoint,
input tuple, sender and output tuple. -/
def inside : Fml :=
  all' 8 (all' 9 (all' 10 (arr (rel 2 8 2) (arr (rel 2 9 0) (arr (rel 2 10 0)
    (.ex 11 ((slot 5 9 11).and
    (.ex 12 ((slot 5 10 12).and (arr (edge 8 11 12)
    (.ex 13 ((slot 7 9 13).and
    (.ex 14 ((slot 7 10 14).and (edge 8 13 14)))))))))))))))

def endpoint : Fml :=
  all' 8 (all' 9 (arr (rel 2 8 2) (arr (rel 2 9 0) (arr (rel 6 8 3)
    (.ex 11 ((slot 5 9 11).and (arr (edge 8 11 4)
    (.ex 13 ((slot 7 9 13).and (edge 8 13 6))))))))))

def reflect : Fml :=
  let give := Fml.ex 7 ((ordered 7).and (fixed.and
    ((PairClause.below 7 6).and (inside.and endpoint))))
  all' 0 (all' 1 (all' 2 (all' 3 (all' 4 (all' 5 (all' 6
    (arr (rel 2 1 0) (arr (slot 5 1 6) (arr (ordered 5) (arr (PairClause.below 5 4)
      (arr (edge 3 6 4) give)))))))))))

def body := PairClause.linear.and (seed.and (shape.and (weaken.and (path.and reflect))))

def safe (scope : List Nat) : Fml → Bool
  | .eq x y => scope.contains x && scope.contains y
  | .rel i x y => decide (i < 7 ∧ x < 30 ∧ y < 30) && scope.contains x && scope.contains y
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

end TBMS.PTO.Sentence

#print axioms TBMS.PTO.Sentence.safe_body


