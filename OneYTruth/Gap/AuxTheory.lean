import OneYTruth.Gap.AuxArithmetic

/-! The finite recursive signature and the precise schemes of C_(K+1).
Free variables in axioms are universally closed by validity. The parameters
of each recursion have fixed slots, with ordinal arguments after the key.
Guards never refer to a variable captured by a binder in the body. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Atom

def used (s : Kind) (i : ℕ) : Atom K r m → Prop
  | .bot => False
  | .numEq x y | .test _ x y => s = .num ∧ (i = x ∨ i = y)
  | .mem x y => (s = .num ∧ i = x) ∨ (s = .set ∧ i = y)
  | .same x y | .below x y => s = .ord ∧ (i = x ∨ i = y)
  | .legal u => s = .ord ∧ ∃ j, i = u j
  | .past u t => s = .ord ∧ ∃ j, i = u j ∨ i = t j
  | .call _ u a => (s = .ord ∧ ∃ j, i = u j) ∨ (s = .num ∧ ∃ j, i = a.num j) ∨
    (s = .set ∧ ∃ j, i = a.real j) ∨ (s = .ord ∧ ∃ j, i = a.ord j)
end Atom

def keys (K : ℕ) : Keys K ℕ := Fin.val
def params (K m : ℕ) : Vars m := ⟨Fin.val,Fin.val,fun i => K+1+i.val⟩

namespace F
def free (s : Kind) (i : ℕ) : F K r m → Prop
  | .atom a => a.used s i
  | .imp p q => free s i p ∨ free s i q
  | .all t j p => (s = t → i ≠ j) ∧ free s i p

def clean : F K r m → Prop
  | .atom _ => True
  | .imp p q => clean p ∧ clean q
  | .all s j p => (s = .ord → K < j) ∧ clean p

def compre (x X : ℕ) (p : F K r m) : F K r m :=
  ex .set X (.all .num x ((atom (.mem x X)).iff p))

def induction (x y : ℕ) (p : F K r m) : F K r m :=
  imp (all .ord y (imp (all .ord x (imp (.atom (.below x y)) p))
                         (all .ord x (imp (.atom (.same x y)) p)))) (all .ord x p)

def bound (n x y : ℕ) (p : F K r m) : F K r m :=
  imp (all .num n (ex .ord x p))
    (ex .ord y (all .num n (ex .ord x ((atom (.below x y)).both p))))

def recursion (i : Fin r) (p : F K r m) : F K r m :=
  (atom (.call i (keys K) (params K m))).iff
    ((atom (.legal (keys K))).both (p.guarded i (keys K)))

def congrCall (j : Fin r) (u w : Keys K ℕ) (a b : Vars m) : F K r m :=
  imp (bundle (fun i => atom (.same (u i) (w i))))
    (imp (bundle (fun i => atom (.numEq (a.num i) (b.num i))))
      (imp (bundle (fun i => atom (.same (a.ord i) (b.ord i))))
        ((atom (.call j u a)).iff (atom (.call j w b)))))
end F

structure Signature (K r m : ℕ) where
  body : Fin r → F K r m
  earlier : ∀ i, Continuations.earlierSymbols i (body i).shape
  clean : ∀ i, (body i).clean
  closed : ∀ i s x, (body i).free s x → x < (if s = .ord then K+1+m else m)

open F
inductive Law : F K r m → Prop where
  | nrefl (x : ℕ) : Law (.atom (.numEq x x))
  | nsym (x y : ℕ) : Law (.imp (.atom (.numEq x y)) (.atom (.numEq y x)))
  | ntrans (x y z : ℕ) :
    Law (.imp (.atom (.numEq x y)) (.imp (.atom (.numEq y z)) (.atom (.numEq x z))))
  | test (t x y z w : ℕ) :
    Law (.imp (.atom (.numEq x y)) (.imp (.atom (.numEq z w))
      ((atom (.test t x z)).iff (.atom (.test t y w)))))
  | mem (x y X : ℕ) :
    Law (.imp (.atom (.numEq x y)) ((atom (.mem x X)).iff (.atom (.mem y X))))
  | orefl (x : ℕ) : Law (.atom (.same x x))
  | osym (x y : ℕ) : Law (.imp (.atom (.same x y)) (.atom (.same y x)))
  | otrans (x y z : ℕ) :
    Law (.imp (.atom (.same x y)) (.imp (.atom (.same y z)) (.atom (.same x z))))
  | below (x y z w : ℕ) :
    Law (.imp (.atom (.same x y)) (.imp (.atom (.same z w))
      ((atom (.below x z)).iff (.atom (.below y w)))))
  | irrefl (x : ℕ) : Law (atom (.below x x)).neg
  | trans (x y z : ℕ) :
    Law (.imp (.atom (.below x y)) (.imp (.atom (.below y z)) (.atom (.below x z))))
  | trichotomy (x y : ℕ) :
    Law (either (.atom (.below x y)) (either (.atom (.same x y)) (.atom (.below y x))))
  | later (x y : ℕ) : x ≠ y → Law (ex .ord y (.atom (.below x y)))
  | calls (j : Fin r) (u w : Keys K ℕ) (a b : Vars m) :
    a.real = b.real → Law (congrCall j u w a b)

inductive Axiom (S : Signature K r m) : F K r m → Prop where
  | law {p} : Law p → Axiom S p
  | arithmetic {p} : numberTruth p → Axiom S (numbers p)
  | natInd : Axiom S (numbers (inductionOn lessIndex))
  | comprehension (x X : ℕ) (p : F K r m) : ¬p.free .set X → Axiom S (compre x X p)
  | ordInd (x y : ℕ) (p : F K r m) : x ≠ y → ¬p.free .ord y → Axiom S (induction x y p)
  | bounded (n x y : ℕ) (p : F K r m) : x ≠ y → ¬p.free .ord y → Axiom S (bound n x y p)
  | recurs (i : Fin r) : Axiom S (recursion i (S.body i))

def theory (S : Signature K r m) : Theory K r m := {p | Axiom S p}

end OmegaY.PTO.Gap.Aux
