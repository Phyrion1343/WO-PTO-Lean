import OneYTruth.ACA.GeoPlanLanguage
import OneYTruth.ACA.GeoPlan

/-! Numerical laws of the sparse plan as pure formulas. The indices of
operations are width, position via a paired argument, successor and fetch.
We use variable 0 for the current stage and 1..5 for cut, endpoint,
threshold, layer and the code transporting surviving positions. -/
namespace OneY.PairPTO.ACA.Transfer.PlanLanguage
open Fml PairClause Function Geo

namespace Term
def width (t : Term) := app 0 t
def pos (t i : Term) := app 1 (pair t i)
def next (t : Term) := app 2 t
def entry (d i : Term) := app 3 (pair d i)
end Term
open Term

variable (s : Nat → Nat) (edgeIndex : Nat)

noncomputable def lt (a b : Term) := atom s (some lessIndex) a b
noncomputable def same (a b : Term) := atom s none a b
noncomputable def edge (t k p x y : Term) :=
  atom s (some edgeIndex) t (pair k (pair p (pair x y)))
noncomputable def fixed (i : Term) := alt (lt s i (v 1)) (lt s i (v 2)).neg
noncomputable def recover : Fml :=
  let t := v 0
  let c := v 1
  let u := v 2
  let θ := v 3
  let k := v 4
  let E := entry (v 5)
  let l := v 6
  let p := v 7
  let x := v 8
  let y := v 9
  let q := v 10
  let old := (fixed s x).and (.ex 10 ((lt s q p).neg.and
    ((lt s q (next t).width).and ((fixed s q).and (edge s edgeIndex t l (E q) (E x) (E y))))))
  let new := (same s y u).and ((lt s x u).and ((same s (E u) c).and
    ((edge s edgeIndex t l p x u).and (alt (lt s l k) ((same s l k).and (lt s p θ))))))
  all' 6 (all' 7 (all' 8 (all' 9 (arr (edge s edgeIndex (next t) l p x y)
    (arr (lt s y u).neg (alt old new))))))

noncomputable def fire : Fml :=
  let t := v 0
  let c := v 1
  let u := v 2
  let θ := v 3
  let k := v 4
  let E := entry (v 5)
  let i := v 6
  let j := v 7
  let w := width t
  let b := width (next t)
  let z := pos (next t) i
  let keep := all' 6 (arr (lt s i c) (same s (E i) i))
  let after := all' 6 (arr (lt s i u).neg (arr (lt s i b)
    ((lt s (E i) c).neg.and (lt s (E i) w))))
  let sorted := all' 6 (all' 7 (arr (lt s i u).neg (arr (lt s i j)
    (arr (lt s j b) (lt s (E i) (E j))))))
  let named := all' 6 (arr (lt s i w) ((fixed s z).and (same s (E z) (pos t i))))
  let copy := all' 6 (all' 7 (all' 8 (all' 9
    (arr (edge s edgeIndex (next t) i j (v 8) (v 9))
      (arr (lt s (v 9) u) (edge s edgeIndex t i j (v 8) (v 9)))))))
  (lt s c u).and ((lt s u w).and ((edge s edgeIndex t k θ c u).and
    (keep.and (after.and (sorted.and (named.and (copy.and (recover s edgeIndex))))))))

noncomputable def transition : Fml :=
  let t := v 0
  let i := v 1
  let j := v 2
  let noEdge := all' 1 (all' 2 (all' 3 (all' 4 (arr
    (edge s edgeIndex (next t) i j (v 3) (v 4)) (edge s edgeIndex t i j (v 3) (v 4))))))
  let noMove := all' 1 (arr (lt s i t.width) (same s (pos (next t) i) (pos t i)))
  let stay := (same s (next t).width t.width).and (noMove.and noEdge)
  all' 0 (alt stay (.ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (fire s edgeIndex)))))))

noncomputable def basic (L K : Nat) : Fml :=
  let t := v 0
  let i := v 1
  let j := v 2
  let x := v 3
  let y := v 4
  let start := all' 0 (arr (all' 1 (lt s i t).neg) (same s t.width (next (next t))))
  let shape := all' 0 (all' 1 (all' 2 (all' 3 (all' 4 (arr (edge s edgeIndex t i j x y)
    ((atom s (some K) i i).and ((lt s x j).neg.and ((lt s x y).and (lt s y t.width)))))))))
  let born := all' 1 (.ex 0 (lt s i t.width))
  let mono := all' 0 (all' 1 (arr (lt s i t).neg (lt s i.width t.width).neg))
  let slot := all' 0 (all' 1 (arr (lt s i t.width) (lt s (pos t i) t.width)))
  let order := all' 0 (all' 1 (all' 2 (arr (lt s i t.width) (arr (lt s j t.width)
    (arr (atom s (some L) i j) (lt s (pos t i) (pos t j)))))))
  start.and (shape.and (born.and (mono.and (slot.and order))))

noncomputable def body (L K : Nat) := (basic s edgeIndex L K).and (transition s edgeIndex)

theorem pure (L K : Nat) : (body s edgeIndex L K).Pure := by
  simp only [body,basic,transition,fire,recover,fixed,edge,lt,same,all',arr,alt,
    Fml.Pure,atom_pure,and_self]

end OneY.PairPTO.ACA.Transfer.PlanLanguage
