import OneYTruth.WeakTR.StageOrder

/-! Lift the previous-stage class to an extensional family on internal objects. The carrier of each name remains a real. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

abbrev Class₂ (A : Numbers B) := Obj A → Obj A → Prop
abbrev Clause (A : Numbers B) := Class₂ A → Class₂ A

def Family (B : Structure N R O) {A : Numbers B} (Γ : Ctx N R O X)
    (J : X → Class₂ A) :=
  ∀ {Y : Type} {Δ : Ctx N R O Y} {π : Y → X} {p q : Y → Obj A},
    Map Δ Γ π → Shown B Δ p → Shown B Δ q → Defined B Δ (fun y => J (π y) (p y) (q y))

def LowClause (F : Clause A) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {J : X → Class₂ A} {p q : X → Obj A},
    Family B Γ J → Shown B Γ p → Shown B Γ q → Defined B Γ (fun i => F (J i) (p i) (q i))

variable (L : Listing a) {H E : O} {h : X → O} {F : Clause A}

def Listing.read (L : Listing a) (H : O) (x y : Obj A) :=
  ∃ i, B.mem i L.dom ∧ node L.g i = x ∧ ∃ Z, Presents A Z y ∧ atStage B H i Z

theorem Listing.family (u : Term Γ.ord h) : Family B Γ (fun i => L.read (h i)) := by
  intro Y Δ π x y m b c
  refine Defined.exN ?_
  intro Z Θ ρ n i v
  refine (Defined.mem v (Term.const _)).and
    ((Defined.arithmetic s ((SetTree.node_def _ L.g _ v).expr.eq (b.comp (n.ground B)))).and
      (Defined.exR ?_))
  intro T Ξ σ k z l
  exact (presents_def s l (c.comp ((n.trans k).ground B))).and
    (Defined.atClass (((m.trans n).trans k).ord u) (k.num v) l)

theorem Listing.wide (H : O) : WRel (L.read H) := by
  intro X Γ x y b c
  exact L.family s (Term.const H) (show Map Γ Γ id from ⟨fun a => a,fun a => a,fun a => a⟩) b c

def Listing.action (L : Listing a) (F : Clause A) (i : N) (Z : R) (H : O) :=
  ∃ p, Presents A Z p ∧ F (L.read H) (node L.g i) p

theorem Listing.low (d : LowClause F) :
    Defined B (three N R O) (fun i => L.action F i.1 i.2.1 i.2.2) := by
  let Γ := three N R O
  have u : Term Γ.num Prod.fst := .inl rfl
  have v : Term Γ.real (fun x => x.2.1) := .inl rfl
  have w : Term Γ.ord (fun x => x.2.2) := .inl rfl
  refine exObj s ?_
  intro Y Δ π m x h
  exact (presents_def s (m.real v) h).and
    (d (J:=fun y => L.read ((π y).2.2)) (L.family s (m.ord w))
      (SetTree.node_def _ L.g _ (m.num u)).expr h)

def prior (J : Class₂ A) (a i x : Obj A) := mem i a ∧ J i x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Listing.earlier {i : N} (p : Earlier B L.dom L.lt E i H) :
    L.read H = prior (L.read E) (node L.g i) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨j,t,rfl,Z,k,m⟩
    obtain ⟨_,l,v⟩ := (p _ _).mp m
    exact ⟨(L.eq _ _).mp l,j,t,rfl,Z,k,v⟩
  rintro ⟨l,j,t,rfl,Z,k,m⟩
  exact ⟨j,t,rfl,Z,k,(p _ _).mpr ⟨t,(L.eq _ _).mpr l,m⟩⟩

#print axioms Listing.low
end Countable
end Inner

end OneY.WeakTR.Source
