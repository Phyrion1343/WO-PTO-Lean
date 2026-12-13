import OneYTruth.ACA.Raw

/-!
# Primitive recursive combinators

Each operand tests whether its output is exactly one. The input to a
bounded quantifier consists of a common parameter and an exclusive bound.
-/
namespace OneY.PairPTO.ACA.Raw
open Nat.Partrec (Code)
open Calibration

def atZero (c : Code) : Code := .comp (.prec (.const 1) .zero) (.pair .zero c)

def bit (c : Code) : Code := .comp (.prec .zero (atZero (.comp .left .right))) (.pair .zero c)

def neg (c : Code) : Code := atZero (bit c)

def con (c d : Code) : Code := .comp (.prec .zero .left) (.pair d (bit c))

def lt (c d : Code) : Code := .comp NatOrder.program (.pair c d)

def eq (c d : Code) : Code := con (neg (lt c d)) (neg (lt d c))

def extend (c : Code) : Code := .comp c (.pair .left (.comp .left .right))

def allBound (c : Code) : Code := .prec (.const 1) (con (.comp .right .right) (extend c))

def exBound (c : Code) : Code := neg (allBound (neg c))

variable {c d : Code}

theorem order_noSearch : NoSearch NatOrder.program := by
  repeat' constructor

theorem atZero_noSearch (h : NoSearch c) : NoSearch (atZero c) :=
  ⟨⟨NoSearch.const 1,trivial⟩,trivial,h⟩

theorem bit_noSearch (h : NoSearch c) : NoSearch (bit c) :=
  ⟨⟨trivial,atZero_noSearch ⟨trivial,trivial⟩⟩,trivial,h⟩

theorem neg_noSearch (h : NoSearch c) : NoSearch (neg c) := atZero_noSearch (bit_noSearch h)

theorem con_noSearch (h : NoSearch c) (g : NoSearch d) : NoSearch (con c d) :=
  ⟨⟨trivial,trivial⟩,g,bit_noSearch h⟩

theorem lt_noSearch (h : NoSearch c) (g : NoSearch d) : NoSearch (lt c d) :=
  ⟨order_noSearch,h,g⟩

theorem eq_noSearch (h : NoSearch c) (g : NoSearch d) : NoSearch (eq c d) :=
  con_noSearch (neg_noSearch (lt_noSearch h g)) (neg_noSearch (lt_noSearch g h))

theorem extend_noSearch (h : NoSearch c) : NoSearch (extend c) :=
  ⟨h,trivial,trivial,trivial⟩

theorem allBound_noSearch (h : NoSearch c) : NoSearch (allBound c) :=
  ⟨NoSearch.const 1,con_noSearch ⟨trivial,trivial⟩ (extend_noSearch h)⟩

theorem exBound_noSearch (h : NoSearch c) : NoSearch (exBound c) :=
  neg_noSearch (allBound_noSearch (neg_noSearch h))

end OneY.PairPTO.ACA.Raw

