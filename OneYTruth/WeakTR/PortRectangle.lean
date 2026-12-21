import OneYTruth.WeakTR.PortNatural

/-! Finite rectangles of (copy number, column) in the model. Point indices remain internal numbers even when a word on a point has transfinite length. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

theorem paired (x : Obj A) (l : IsFinite b) :
    ∃ d, IsFinite d ∧ ∀ z, mem z d ↔ ∃ y, mem y b ∧ z = pair x y := by
  let K y z := z = pair x y
  have w : WRel K := fun i j => Defined.arithmetic s (j.eq ((Expr.const _ x).pair i))
  exact SmallSet.finite_image s (J:=K) w (fun _ _ _ i j => i.trans j.symm) l

theorem finite_rows (p : IsFinite a) (q : IsFinite b)
    (r : ∀ z, mem z d ↔ Ports.Row a b z) : IsFinite d := by
  let P (a : Obj A) := ∃ d, IsFinite d ∧ ∀ z, mem z d ↔ Ports.Row a b z
  have w : Wide P := by
    intro X Γ a h
    refine exObj s ?_
    intro Y Δ π m d v
    refine (Defined.arithmetic s v.fin).and (allObj s ?_)
    intro Z Θ ρ n z l
    refine (Defined.arithmetic s (l.mem (v.comp (n.ground B)))).iff (exObj s ?_)
    intro U Λ τ f x i
    refine exObj s ?_
    intro W Ψ σ g y j
    let a₀ := h.comp ((m.trans (n.trans (f.trans g))).ground B)
    let i₀ := i.comp (g.ground B)
    exact Defined.arithmetic s (((l.comp ((f.trans g).ground B)).eq (i₀.pair j)).and
      ((i₀.mem a₀).and (j.mem (.const _ b))))
  have first : P (zero A) :=
    ⟨_,SmallSet.empty A,fun _ => iff_of_false (SetTree.zero _ _)
      (fun ⟨_,_,_,m,_⟩ => SetTree.zero _ _ m)⟩
  have y : P a := by
    refine SmallSet.induct s (S:=P) w first ?_ p
    rintro a x u ⟨v,f,l⟩ h
    obtain ⟨g,t,k⟩ := paired s x q
    obtain ⟨d,c,j⟩ := SmallSet.union s f t
    refine ⟨d,c,fun z => ?_⟩
    rw [j,l,k]
    constructor
    · rintro (⟨i,j,rfl,m,n⟩|⟨j,n,rfl⟩)
      · exact ⟨_,_,rfl,(h _).mpr (.inl m),n⟩
      exact ⟨_,_,rfl,(h _).mpr (.inr rfl),n⟩
    rintro ⟨i,j,rfl,m,n⟩
    rcases (h _).mp m with k|rfl
    · exact .inl ⟨_,_,rfl,k,n⟩
    exact .inr ⟨_,n,rfl⟩
  obtain ⟨_,l,v⟩ := y
  exact (SetTree.ext fun z => (v z).trans (r z).symm) ▸ l

def Tile (x u n z : Obj A) :=
  ∃ k i, z = pair k i ∧ Le k n ∧ mem i u ∧ (k = zero A ∨ Le x i)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem tile_iff : Tile x u a (pair k i) ↔ Le k a ∧ mem i u ∧ (k = zero A ∨ Le x i) := by
  constructor
  · rintro ⟨_,_,c,v⟩
    obtain ⟨rfl,rfl⟩ := pair_split c
    exact v
  exact fun v => ⟨_,_,rfl,v⟩

#print axioms finite_rows
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
