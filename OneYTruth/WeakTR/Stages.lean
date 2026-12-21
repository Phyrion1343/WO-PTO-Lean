import OneYTruth.WeakTR.LocalComprehension

/-! Transport induction on the external number sort to an internally coded order. Only the real-coded domain is used. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Stages
variable {D R₀ : Real A} {G : Obj A}


abbrev Entry {A : Numbers B} (f : Obj A) := Graph.Entry (V A) f

structure Order (D R₀ : Real A) (G : Obj A) : Prop where
  wo : InternalWO B D.val R₀.val
  inside : L G
  spec : ∀ i j, Entry G (num A i) (num A j) ↔ before B R₀.val i j

def UpTo (G i j : Obj A) := j = i ∨ Entry G j i

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Order.restrict (o : Order D R₀ G) (a : mem i (unbox A D))
    (b : mem j (unbox A D)) (h : UpTo G i j)
    (w : mem x (unbox A D)) (l : Entry G x j) : Entry G x i := by
  rcases h with rfl|u
  · exact l
  obtain ⟨k,rfl⟩ := (numbers _ _).mp (subset _ _ _ a)
  obtain ⟨n,rfl⟩ := (numbers _ _).mp (subset _ _ _ b)
  obtain ⟨m,rfl⟩ := (numbers _ _).mp (subset _ _ _ w)
  exact (o.spec _ _).mpr (((o.wo.1 _ ((bits _ _ _).mp w)).2 _ ((bits _ _ _).mp b)).2 _
    ((bits _ _ _).mp a) ((o.spec _ _).mp l) ((o.spec _ _).mp u))

omit [Nonempty R] [Nonempty O] in
theorem Order.induct (o : Order D R₀ G) {P : Obj A → Prop} (d : Wide P)
    (h : ∀ i, mem i (unbox A D) →
      (∀ j, mem j (unbox A D) → Entry G j i → P j) → P i) :
    ∀ i, mem i (unbox A D) → P i := by
  have e : Defined B (one N R O) (fun i => P (num A i)) :=
    d (Expr.num A (show Term (one N R O).num id from .inl rfl))
  have z : ∀ i, B.mem i D.val → P (num A i) := by
    refine Source.induction s o.wo.2 e ?_
    intro i g p
    apply h _ ((bits _ _ _).mpr g)
    intro j b l
    obtain ⟨k,rfl⟩ := (numbers _ _).mp (subset _ _ _ b)
    exact p _ ((bits _ _ _).mp b) ((o.spec _ _).mp l)
  intro i a
  obtain ⟨n,rfl⟩ := (numbers _ _).mp (subset _ _ _ a)
  exact z _ ((bits _ _ _).mp a)

abbrev Rule (A : Numbers B) := Obj A → Obj A → Obj A → Prop

def Visible (P : Rule A) :=
  ∀ {X : Type} {Γ : Set (X → Obj A)} {f i x : X → Obj A}, Relative.Term Γ f →
    Relative.Term Γ i → Relative.Term Γ x →
      Relative.Def Γ (fun y => P (f y) (i y) (x y))

def Prior (D : Real A) (G t : Obj A) (J : Obj A → Obj A → Prop) (f i : Obj A) :=
  ∀ j, mem j (unbox A D) → Entry G j i → ∀ x, mem x t → IsReal x →
    (J j x ↔ Entry f j x)

def Fits (D : Real A) (G t : Obj A) (J : Obj A → Obj A → Prop) (P : Rule A) :=
  ∀ f, L f → ∀ i, mem i (unbox A D) → Prior D G t J f i →
    ∀ x, mem x t → IsReal x → (J i x ↔ P f i x)

def Good (D : Real A) (G t : Obj A) (P : Rule A) (f i : Obj A) :=
  ∀ j, mem j (unbox A D) → UpTo G i j → ∀ x, mem x t → IsReal x →
    (Entry f j x ↔ P f j x)

def available (D : Real A) (G t : Obj A) (P : Rule A) (i : Obj A) :=
  ∃ f, L f ∧ Good D G t P f i

def unionOf (D : Real A) (G t : Obj A) (P : Rule A) (i x : Obj A) :=
  ∃ f, L f ∧ Good D G t P f i ∧ Entry f i x

#print axioms Order.induct
end Stages

end Inner

end OneY.WeakTR.Source
