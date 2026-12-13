import OneYTruth.OmegaPTO.FormulaPlan
import OneYTruth.ACA.GeoPlanReading

/-! Pure first-order laws of the numerical plan. Slots 4, 5 and 6 of
the term language are constant operators naming the arity, number of
layers and zero. -/
namespace OmegaY.PTO.Sentence.Local.Syntax
open OneY.PairPTO.ACA Fml Transfer PlanLanguage Term
open Term (entry)
variable (s : Nat → Nat) (e : Nat)
noncomputable section

def arity := app 4 (v 0)
def layers := app 5 (v 0)
def z := app 6 (v 0)
def smaller (p i q j : Nat) : Fml :=
  let a := entry (v p) (v i)
  let b := entry (v q) (v j)
  .ex 14 ((same s (next (v 14)) a).and
    (alt (same s z b) (.ex 15 ((same s (next (v 15)) b).and (lt s (v 14) (v 15))))))

def fits (p x : Nat) : Fml :=
  let a := entry (v p) (v 12)
  let within := alt (same s z a) (.ex 13
    ((same s (next (v 13)) a).and (lt s (v x) (v 13)).neg))
  all' 12 (arr (lt s (v 12) arity)
    (within.and (all' 13 (arr (lt s (v 13) (v 12)) (smaller s p 12 p 13).neg))))

def earlier (p q : Nat) : Fml :=
  .ex 12 ((lt s (v 12) arity).and ((smaller s p 12 q 12).and
    (all' 13 (arr (lt s (v 13) (v 12)) (same s (entry (v p) (v 13)) (entry (v q) (v 13)))))))

def below (p q : Nat) : Fml :=
  alt (earlier s p q) (all' 12 (arr (lt s (v 12) arity)
    (same s (entry (v p) (v 12)) (entry (v q) (v 12)))))

def fromOld : Fml :=
  let a := entry (v 10) (v 12)
  let b := entry (v 11) (v 12)
  let x := v 13
  all' 12 (arr (lt s (v 12) arity)
    (alt ((same s z a).and (same s z b)) (.ex 13 ((same s (next x) a).and
      ((fixed s x).and (same s (next (entry (v 5) x)) b))))))

def recovery : Fml :=
  let t := v 0
  let c := v 1
  let u := v 2
  let k := v 4
  let E := entry (v 5)
  let l := v 6
  let p := v 7
  let x := v 8
  let y := v 9
  let old := (fixed s x).and (.ex 10 (.ex 11 ((fits s 10 8).and ((below s 7 10).and
    ((fromOld s).and (edge s e t l (v 11) (E x) (E y)))))))
  let new := (same s y u).and ((lt s x u).and ((same s (E u) c).and
    ((edge s e t l p x u).and (alt (lt s l k) ((same s l k).and (earlier s 7 3))))))
  all' 6 (all' 7 (all' 8 (all' 9 (arr (edge s e (next t) l p x y)
    (arr (lt s y u).neg (alt old new))))))

def action : Fml :=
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
    (arr (edge s e (next t) i j (v 8) (v 9))
      (arr (lt s (v 9) u) (edge s e t i j (v 8) (v 9)))))))
  (lt s c u).and ((lt s u w).and ((edge s e t k θ c u).and
    (keep.and (after.and (sorted.and (named.and (copy.and (recovery s e))))))))

def step : Fml :=
  all' 0 (.ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (action s e))))))

def main (L : Nat) : Fml :=
  let t := v 0
  let i := v 1
  let j := v 2
  let x := v 3
  let y := v 4
  let start := all' 0 (arr (all' 1 (lt s i t).neg) (same s t.width (next (next t))))
  let shape := all' 0 (all' 1 (all' 2 (all' 3 (all' 4 (arr (edge s e t i j x y)
    ((lt s i layers).and ((fits s 2 3).and ((lt s x y).and (lt s y t.width)))))))))
  let born := all' 1 (.ex 0 (lt s i t.width))
  let mono := all' 0 (all' 1 (arr (lt s i t).neg (lt s i.width t.width).neg))
  let slot := all' 0 (all' 1 (arr (lt s i t.width) (lt s (pos t i) t.width)))
  let order := all' 0 (all' 1 (all' 2 (arr (lt s i t.width) (arr (lt s j t.width)
    (arr (atom s (some L) i j) (lt s (pos t i) (pos t j)))))))
  start.and (shape.and (born.and (mono.and (slot.and order))))

def laws (L : Nat) := (main s e L).and (step s e)

theorem pure_laws (L : Nat) : (laws s e L).Pure := by
  simp only [laws,main,step,action,recovery,fromOld,below,earlier,fits,smaller,fixed,
    edge,lt,same,all',arr,alt,Fml.Pure,atom_pure,and_self]

end
end OmegaY.PTO.Sentence.Local.Syntax
