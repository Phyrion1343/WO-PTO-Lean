import OneYTruth.Gap.AuxTheory
import OneYTruth.Gap.AuxComplete
import OneYTruth.ACA.RawPA

/-!
The third sort of the tableau language here names classes on ℕ × ℝ.
Only the indicated application atom is used. No ordinal laws, order
predicates on classes, or auxiliary recursion axioms are included.
The arithmetic signature includes the defining equation of the
canonical pairing function used by the program indices.
Reals are named extensionally, and may have several names.
-/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

abbrev Form := F 0 1 1
abbrev Structure (N R C : Type) := Frame 0 1 1 N R C
abbrev Diagram := Named 0 1 1

def occ (Z i X : ℕ) : Form :=
  .atom (.call 0 (fun _ => Z) ⟨fun _ => i, fun _ => X, fun _ => Z⟩)
def bit (i X : ℕ) : Form := .atom (.mem i X)
def equ (i j : ℕ) : Form := .atom (.numEq i j)
def tst (t x y : ℕ) : Form := .atom (.test t x y)

/-- Formulas of the schemes may have free class parameters. -/
inductive Low : Form → Prop where
  | bot : Low .bot
  | equ (i j) : Low (equ i j)
  | tst (t i j) : Low (tst t i j)
  | bit (i X) : Low (bit i X)
  | occ (Z i X) : Low (occ Z i X)
  | imp {p q} : Low p → Low q → Low (.imp p q)
  | num {p} (i) : Low p → Low (.all .num i p)
  | real {p} (X) : Low p → Low (.all .set X p)

def sameReal (X Y : ℕ) : Form := .all .num 0 ((bit 0 X).iff (bit 0 Y))

/-- D is a domain real and L is the real coding the strict relation.
Number 3 is local to decoding the two projections. -/
def edge (L i j : ℕ) : Form :=
  F.ex .num 3 ((tst Raw.fstIndex 3 i).both ((tst Raw.sndIndex 3 j).both (bit 3 L)))

def chain (D L : ℕ) : Form :=
  .all .num 0 ((bit 0 D).imp <| (edge L 0 0).neg.both <|
    .all .num 1 ((bit 1 D).imp <|
      (F.either (equ 0 1) (F.either (edge L 0 1) (edge L 1 0))).both <|
        .all .num 2 ((bit 2 D).imp <| (edge L 0 1).imp <|
          (edge L 1 2).imp (edge L 0 2))))

def founded (D L : ℕ) : Form :=
  .all .set 3 ((F.ex .num 0 ((bit 0 D).both (bit 0 3))).imp <|
    F.ex .num 0 ((bit 0 D).both <| (bit 0 3).both <|
      .all .num 1 ((bit 1 D).imp <| (bit 1 3).imp (edge L 1 0).neg)))

/-- Only the restriction of L to D matters. The universal subset test
is over the real sort *of the model*. -/
def wellOrder : Form := (chain 1 2).both (founded 1 2)

def collect (i X Z : ℕ) (p : Form) : Form :=
  F.ex .ord Z (.all .num i (.all .set X ((occ Z i X).iff p)))

/-- The history object is the strict restriction of the output (class 1)
at the current stage (number 0). -/
def history : Form :=
  .all .num 1 (.all .set 0 ((occ 0 1 0).iff <|
    (bit 1 1).both <| (edge 2 1 0).both (occ 1 1 0)))

/-- Recursion binds a fresh output. The body has designated free slots
0 in the three sorts for the stage, argument, and history. The remaining
parameters are unrestricted, apart from freshness of the output. -/
def recursion (p : Form) : Form :=
  wellOrder.imp (F.ex .ord 1 (.all .num 0 (F.ex .ord 0
    (history.both (.all .set 0 ((occ 1 0 0).iff ((bit 0 1).both p)))))))

/-- A pair of reals X,Y coded by the disjoint tags (i,i) and (i,i+1). -/
def joinReal (X Y : ℕ) : Form :=
  .all .num 1 ((bit 1 3).iff <| F.ex .num 2 ((tst Raw.fstIndex 1 2).both <|
    F.either ((tst Raw.sndIndex 1 2).both (bit 2 X))
      (F.ex .num 3 ((tst Raw.succIndex 2 3).both <|
        (tst Raw.sndIndex 1 3).both (bit 2 Y)))))

def precedes (X Y : ℕ) : Form :=
  F.ex .set 3 ((joinReal X Y).both (occ 0 0 3))

def realLinear : Form :=
  .all .set 0 ((precedes 0 0).neg.both <| .all .set 1
    ((F.either (sameReal 0 1) (F.either (precedes 0 1) (precedes 1 0))).both <|
      .all .set 2 ((precedes 0 1).imp <| (precedes 1 2).imp (precedes 0 2))))

def realFounded : Form :=
  .all .ord 1 ((F.ex .set 0 (occ 1 0 0)).imp <| F.ex .set 0
    ((occ 1 0 0).both <| .all .set 1 ((occ 1 0 1).imp (precedes 1 0).neg)))

/-- A single section of a single class well-orders the reals.
All unary classes are available as sections by class comprehension. -/
def globalOrder : Form := F.ex .num 0 (F.ex .ord 0 (realLinear.both realFounded))

inductive Ax (choice : Bool) : Form → Prop where
  | refl (x) : Ax choice (equ x x)
  | symm (x y) : Ax choice ((equ x y).imp (equ y x))
  | trans (x y z) : Ax choice ((equ x y).imp ((equ y z).imp (equ x z)))
  | test (t x y z w) :
    Ax choice ((equ x y).imp ((equ z w).imp ((tst t x z).iff (tst t y w))))
  | mem (x y X) : Ax choice ((equ x y).imp ((bit x X).iff (bit y X)))
  | ext (x y X Y Z) : Ax choice ((equ x y).imp <|
      (sameReal X Y).imp ((occ Z x X).iff (occ Z y Y)))
  | arithmetic {p} : p ∈ paBase → Ax choice (F.numbers p)
  | natInd : Ax choice (F.numbers (inductionOn lessIndex))
  | sets (i X) {p} : Low p → ¬p.free .set X → Ax choice (F.compre i X p)
  | classes (i X Z) {p} : Low p → ¬p.free .ord Z → Ax choice (collect i X Z p)
  | recurs {p} : Low p → ¬p.free .ord 1 → Ax choice (recursion p)
  | global : choice = true → Ax choice globalOrder

def theory (choice : Bool) : Theory 0 1 1 := {p | Ax choice p}

/-- Provability in the finite classical tableau calculus. -/
def proves (choice : Bool) (P : Presentation) :=
  Refute (theory choice) (target P)

theorem finite {choice : Bool} {P : Presentation} (h : proves choice P) :
    ∃ S : Theory 0 1 1, S.Finite ∧ S ⊆ theory choice ∧ Refute S (target P) :=
  Refute.finite h

theorem models_iff (choice : Bool) (P : Presentation) :
    proves choice P ↔ ∀ B : Diagram, Models B (theory choice) →
      ∀ v, ¬Accepts B v (target P) := iff_models

#print axioms models_iff

end OneY.WeakTR.Source
