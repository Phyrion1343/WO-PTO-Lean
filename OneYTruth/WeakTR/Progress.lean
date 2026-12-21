import OneYTruth.WeakTR.Private

/-! The progressiveness test with an ordered pair of arguments for each edge. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native Seed Function

namespace Run
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {s u t : ZeroY.Expr} {a b c x y z n i j r N k l : ℕ} {f g : ℕ → ℕ}

open Calibration
variable {w v d : World} {P : Presentation} {p q : Price}

namespace Value
variable {A B C : Value}

open OmegaY.PTO.Gap.Aux Source

open Meaning Store
noncomputable section
variable {σ τ : Store} {φ ψ : Source.Form} {D : ℕ} {δ : Bool}

variable {L M X Y : RealName} {m : ℕ}

variable {E : Diagram} {R U : Vault}

theorem RealName.twice (X : RealName) (f g) (j : ℕ) :
    ((X.map f).get j).map g = (X.map (g ∘ f)).get j := Value.comp _ _ _

def implications (P : Presentation) (E : Diagram) (X : RealName) (i : ℕ) :
    Family numbers where
  fee := ((Price.lit 2).join (Price.lit 2).up).up
  body f j := arr P ((E.map f).link j i) ((X.map f).get j)
  grade f j := by rw [arr_fee,(X.map f).small]; rfl
  subst f g j := by rw [arr_move,Diagram.link_map,Diagram.compose,RealName.twice]; rfl

def priorAll (P : Presentation) (E : Diagram) (X : RealName) (i : ℕ) :=
  universal P (implications P E X i)

theorem prior_map (P : Presentation) (E : Diagram) (X : RealName) (i : ℕ) (f) :
    (priorAll P E X i).map f = priorAll P (E.map f) (X.map f) i := by
  rw [priorAll,universal_map,priorAll]
  simp only [Family.map,implications,Diagram.compose,RealName.compose,Price.map]

theorem prior_same (e : Like w X Y) (P : Presentation) (E : Diagram) (i : ℕ) :
    Same w (priorAll P E X i) (priorAll P E Y i) :=
  Same.all (F:=implications P E X i) (G:=implications P E Y i) rfl
    (fun f j => Same.arr (Same.refl _ _) (e.map f j) P) P

theorem prior_bound (e : E.ok a) (l : X.ok a) (P : Presentation) (i : ℕ) :
    (priorAll P E X i).Bound a := by
  intro f g m
  rw [prior_map,prior_map,e.fixed m,show X.map f = X.map g from RealName.sort.support l m]

def increments (P : Presentation) (E : Diagram) (X : RealName) : Family numbers where
  fee := (((implications P E X 0).fee.up.up).join (Price.lit 2).up).up
  body f i := arr P (priorAll P (E.map f) (X.map f) i) ((X.map f).get i)
  grade f i := by rw [arr_fee,(X.map f).small]; rfl
  subst f g i := by rw [arr_move,prior_map,Diagram.compose,RealName.compose,RealName.twice]; rfl

def progressive (P : Presentation) (E : Diagram) (X : RealName) :=
  universal P (increments P E X)

theorem progressive_map (P : Presentation) (E : Diagram) (X : RealName) (f) :
    (progressive P E X).map f = progressive P (E.map f) (X.map f) := by
  rw [progressive,universal_map,progressive]
  simp only [Family.map,increments,implications,Diagram.compose,RealName.compose,Price.map]

theorem progressive_bound (e : E.ok a) (l : X.ok a) (P : Presentation) :
    (progressive P E X).Bound a := by
  intro f g m
  rw [progressive_map,progressive_map,e.fixed m,
    show X.map f = X.map g from RealName.sort.support l m]

def items (X : RealName) : Family numbers where
  fee := .lit 2
  body f i := (X.map f).get i
  grade f i := (X.map f).small i
  subst f g j := X.twice f g j

def itemAll (P : Presentation) (X : RealName) := universal P (items X)

theorem item_map (P : Presentation) (X : RealName) (f) :
    (itemAll P X).map f = itemAll P (X.map f) := by
  rw [itemAll,universal_map,itemAll]
  simp only [Family.map,items,RealName.compose,Price.map]

def indTests (P : Presentation) (E : Diagram) : Family RealName.sort where
  fee := ((increments P E RealName.outside).fee.up.up.join
    (items RealName.outside).fee.up.up.up).up
  body f X := arr P (progressive P (E.map f) X) (itemAll P X)
  grade _ _ := rfl
  subst f g X := by rw [arr_move,progressive_map,item_map,Diagram.compose]; rfl

def indAll (P : Presentation) (E : Diagram) := universal P (indTests P E)

theorem ind_map (P : Presentation) (E : Diagram) (f) :
    (indAll P E).map f = indAll P (E.map f) := by
  rw [indAll,universal_map,indAll]
  simp only [Family.map,indTests,increments,items,implications,Diagram.compose,Price.map]

theorem ind_bound (h : E.ok a) (P : Presentation) : (indAll P E).Bound a := by
  intro f g m
  rw [ind_map,ind_map,h.fixed m]

theorem ind_cost (P : Presentation) (E : Diagram) (s) :
    (indAll P E).fee.cost s = 12 := rfl

#print axioms prior_same
#print axioms ind_cost

end

end Value

end Run

end OneY.WeakTR
