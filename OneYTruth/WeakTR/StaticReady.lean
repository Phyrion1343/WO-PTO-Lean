import OneYTruth.WeakTR.StaticIndexed

/-! Static initial labelling and descent from any internal starting length over any real-coded ordinal price interval. -/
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

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

namespace Static
variable {C R₀ : Obj A → Obj A} {D₀ : Obj A}
open scoped Classical

theorem all_points (o : IsOrd D₀) (n : N) :
    ∃ F, Above F (num A n) D₀ ∧ ∀ x y, mem x y → Through y (num A n) →
      ∀ i, mem i D₀ → (language s A).edge i (F x) (F y) := by
  obtain ⟨K,H,k,c,b,t⟩ := supply s o
  obtain ⟨F,f,h⟩ := as_map s c
  have u (x) (l : Through x (num A n)) : mem x (omega A) := by
    rcases l with r|rfl
    · exact (omega_ord A).1 _ (full A n) _ r
    exact full _ _
  have v (x) (l : Through x (num A n)) : Stable K D₀ (F x) := by
    obtain ⟨i,rfl⟩ := (numbers A _).mp (u _ l)
    rw [h]
    exact b i
  have inc : Rising F (num A n) := by
    intro x y a d
    obtain ⟨j,rfl⟩ := (numbers A _).mp (u _ d)
    obtain ⟨i,rfl⟩ := (numbers A _).mp ((omega_ord A).1 _ (full A j) _ a)
    rw [h,h]
    exact increase s c (fun i => (b i).1) t i j a
  refine ⟨F,⟨⟨f,(v _ (.inr rfl)).1,inc⟩,fun x e => (v x e).2.1⟩,?_⟩
  intro x y l d i r
  have m : Through x (num A n) := .inl (d.down (numeral_ord _ n) l)
  exact k.compare s r ((v _ m).2.2 _ r) ((v _ d).2.2 _ r) (inc _ _ l d)

variable {M₀ L₀ : Class₂ A}

theorem run (p : WRel M₀) (t : WRel L₀) (r : Cycle D₀ M₀ L₀)
    (j : WRel J) (m : ∀ z y e u, M₀ z (pair e u) → J z y → ∃ i, L₀ z (pair y (num A i)))
    (o : IsOrd D₀) (n : N) (v : M₀ x (pair e (num A n)))
    (q : Quotes e K C) (l : Shape (num A n) K)
    (b : ∀ x y, K x y → mem (C (pair x y)) D₀) : ¬Play.Bad J x := by
  obtain ⟨F,h,k⟩ := all_points s o n
  exact terminates s p t r j m ⟨e,_,v,save s q l ⟨h,fun x y z =>
    k _ _ (l.2 _ _ z).1 (l.2 _ _ z).2 _ (b x y z)⟩⟩

#print axioms run
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
