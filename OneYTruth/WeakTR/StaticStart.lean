import OneYTruth.WeakTR.StaticMacro

/-! Static starting rows of arbitrary internal width. Every point lies strictly beyond the chosen price bound. -/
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

def Stable (K : Class₂ A) (D₀ x : Obj A) :=
  IsOrd x ∧ mem D₀ x ∧ ∀ i, mem i D₀ → K i x

theorem stable_def (q : WRel K) (D₀ : Obj A) : Wide (Stable K D₀) := by
  intro X Γ x k
  refine (Defined.arithmetic s k.ordinal).and
    ((Defined.arithmetic s ((Expr.const _ D₀).mem k)).and (allObj s ?_))
  intro Y Δ π m y h
  exact (Defined.arithmetic s (h.mem (.const _ D₀))).imp (q h (k.comp (m.ground B)))

theorem supply (o : IsOrd D₀) :
    ∃ K, ∃ F : N → Obj A, (language s A).Column D₀ K ∧ Indexed F ∧
      (∀ i, Stable K D₀ (F i)) ∧ ∀ i, mem (F i) (F (A.raw.S i)) := by
  obtain ⟨K,b⟩ := (language s A).column s o
  obtain ⟨u,p,q⟩ := ordinal_next o
  obtain ⟨w,g,l,t⟩ := b.high s p q.1
  have e : Stable K D₀ w := ⟨g,g.1 _ l _ q.1,t⟩
  let R x y := Stable K D₀ x → Stable K D₀ y ∧ mem x y
  have d : Wide (Stable K D₀) := stable_def s (K:=K) b.wide D₀
  have a : WRel R := fun x y => (d x).imp ((d y).and (Defined.arithmetic s (x.mem y)))
  have h (x) : ∃ y, R x y := by
    by_cases v : Stable K D₀ x
    · obtain ⟨y,j,k,m⟩ := b.high s v.1 v.2.1
      exact ⟨y,fun _ => ⟨⟨j,j.1 _ k _ v.2.1,m⟩,k⟩⟩
    exact ⟨x,fun z => (v z).elim⟩
  obtain ⟨F,c,z,m⟩ := dep s (J:=R) a h w
  have k := along s (Q:=Stable K D₀) c d (z.symm ▸ e) (fun i v => (m i v).1)
  exact ⟨K,F,b,c,k,fun i => (m i (k i)).2⟩

#print axioms supply
end Static
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
