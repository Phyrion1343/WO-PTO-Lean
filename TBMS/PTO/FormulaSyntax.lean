import TBMS.PTO.FormulaPlan
import OneYTruth.ACA.GeoPlanReading

namespace TBMS.PTO.Sentence.Local.Syntax
open OneY.PairPTO.ACA Fml Transfer PlanLanguage Term
open Term (entry)
variable (s : Nat → Nat) (e Q : Nat)
noncomputable section

def z := app 6 (v 0)

def recovery : Fml :=
  let t := v 0
  let c := v 1
  let u := v 2
  let E := entry (v 5)
  let l := v 6
  let p := v 7
  let x := v 8
  let y := v 9
  let keep := Fml.ex 10 ((alt (same s l (v 10)) (atom s (some Q) l (v 10))).and
    (edge s e t (v 10) z (E x) (E y)))
  let via := Fml.ex 10 ((edge s e t l z (E x) (v 10)).and (edge s e t l z (v 10) (E y)))
  let seed := (same s (E x) (pos t z)).and (same s (E y) (pos t (next z)))
  let old := (fixed s x).and ((fixed s y).and (alt keep (alt via seed)))
  let endpoint := (same s y u).and ((lt s x u).and ((same s (E u) c).and
    ((edge s e t l z x u).and (atom s (some Q) l (v 3)))))
  let copy := (lt s y u).and (edge s e t l z x y)
  all' 6 (all' 7 (all' 8 (all' 9 (arr (edge s e (next t) l p x y)
    (alt copy (alt endpoint old))))))

def action : Fml :=
  let t := v 0
  let c := v 1
  let u := v 2
  let θ := v 3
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
  (lt s c u).and ((lt s u w).and ((edge s e t θ Syntax.z c u).and
    (keep.and (after.and (sorted.and (named.and (recovery s e Q)))))))

def step : Fml :=
  all' 0 (.ex 1 (.ex 2 (.ex 3 (.ex 5 (action s e Q)))))

def main (L : Nat) : Fml :=
  let t := v 0
  let i := v 1
  let j := v 2
  let x := v 3
  let y := v 4
  let start := (same s z.width (next (next z))).and ((same s (pos z z) z).and
    (same s (pos z (next z)) (next z)))
  let shape := all' 0 (all' 1 (all' 2 (all' 3 (all' 4 (arr (edge s e t i j x y)
    ((lt s i t.width).and ((lt s x y).and (lt s y t.width))))))))
  let born := all' 1 (.ex 0 (lt s i t.width))
  let mono := all' 0 (all' 1 (arr (lt s i t).neg (lt s i.width t.width).neg))
  let slot := all' 0 (all' 1 (arr (lt s i t.width) (lt s (pos t i) t.width)))
  let order := all' 0 (all' 1 (all' 2 (arr (lt s i t.width) (arr (lt s j t.width)
    (arr (atom s (some L) i j) (lt s (pos t i) (pos t j)))))))
  start.and (shape.and (born.and (mono.and (slot.and order))))

def laws (L : Nat) := (main s e L).and (step s e Q)

theorem pure_laws (L : Nat) : (laws s e Q L).Pure := by
  simp only [laws,main,step,action,recovery,fixed,
    edge,lt,same,all',arr,alt,Fml.Pure,atom_pure,and_self]

end
end TBMS.PTO.Sentence.Local.Syntax

