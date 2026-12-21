import OneYTruth.WeakTR.PortWordBuild

/-! Internal finite graphs with prescribed values. Formation uses low separation and finite images, not a choice of externally many columns. -/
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

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

def Exact (D : Class₂ A) (d f : Obj A) :=
  ∀ z, mem z f ↔ ∃ i v, z = pair i v ∧ mem i d ∧ D i v

def MapOn (D : Class₂ A) (d : Obj A) :=
  ∀ i, mem i d → ∃! v, D i v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.get (q : Exact D d f) : lookup f i v ↔ mem i d ∧ D i v := by
  rw [lookup,SetTree.entry_iff,q]
  constructor
  · rintro ⟨_,_,h,l⟩
    obtain ⟨rfl,rfl⟩ := pair_split h
    exact l
  exact fun a => ⟨_,_,rfl,a⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MapOn.single (p : MapOn D d) (h : mem i d) (q : D i x) (r : D i y) : x = y :=
  (p _ h).unique q r

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.single (t : Exact D d f) (p : MapOn D d) : Single (lookup f) := by
  intro i x y u v
  obtain ⟨l,k⟩ := t.get.mp u
  exact p.single l k (t.get.mp v).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.unique (p : Exact D d f) (q : Exact D d g) : f = g :=
  SetTree.ext (fun z => (p z).trans (q z).symm)

theorem graph (v : WRel D) (l : IsFinite d) (c : MapOn D d) :
    ∃ f, IsFinite f ∧ Exact D d f := by
  let E (i z : Obj A) := mem i d ∧ ∃ x, z = pair i x ∧ D i x
  have w : WRel E := by
    intro X Γ i z h u
    refine (Defined.arithmetic s (h.mem (.const _ d))).and (exObj s ?_)
    intro Y Δ π m x a
    let j := h.comp (m.ground B)
    exact (Defined.arithmetic s ((u.comp (m.ground B)).eq (j.pair a))).and (v j a)
  have k : Single E := by
    rintro i y z ⟨b,_,rfl,h⟩ ⟨_,_,rfl,h'⟩
    rw [c.single b h h']
  obtain ⟨f,u,r⟩ := SmallSet.finite_image s (J:=E) w (fun _ _ _ p q => k p q) l
  refine ⟨_,u,fun z => (r z).trans ?_⟩
  constructor
  · rintro ⟨i,l,_,x,rfl,h⟩
    exact ⟨_,_,rfl,l,h⟩
  rintro ⟨i,x,rfl,l,h⟩
  exact ⟨_,l,l,_,rfl,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.inside (h₀ : SetTree.Closed scene) (v : IsFinite f) (k : Exact D d f)
    (a : mem d scene) (l : ∀ i v, mem i d → D i v → mem v scene) : mem f scene := by
  refine h₀.finite ?_ v
  intro z p
  obtain ⟨i,v,rfl,n,t⟩ := (k z).mp p
  exact h₀.pair (h₀.trans _ a _ n) (l _ _ n t)

#print axioms graph
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
