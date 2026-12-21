import OneYTruth.WeakTR.PortRightLowStock

/-! Represent each of the two definable classes by a bounded set of pairs. No external choice of a trajectory is used. -/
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

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

def Mounted (M : ℕ) (ι : N) (K : Class₂ A) (z a : Obj A) :=
  ∃ g h d p f l, z = Diagram d p f l ∧
    Topped ht₀ M ι K (lookup g) (lookup h) d p f l a

variable {ht₀ : ModelOf numberTruth B.test B.sets}

omit [Nonempty N] [Nonempty R] in
theorem known_table (g : Obj A) : WRel (lookup g) :=
  fun p q => Defined.arithmetic s ((Expr.const _ g).entry p q)

theorem Topped.mount (p : Topped ht₀ M ι₀ K D J d p₀ f l₀ a)
    (low : WRel D) (tab : WRel J) :
    Mounted ht₀ M ι₀ K (Diagram d p₀ f l₀) a := by
  obtain ⟨g,h⟩ := table s (J:=D) low d (width ht₀ A M ι₀)
  have eq : lookup g = D := by
    funext i x
    exact propext ((h i x).trans ⟨fun q => q.2.2,fun q =>
      ⟨(p.1.ends q).1,(p.1.ends q).2.2,q⟩⟩)
  obtain ⟨t,k⟩ := SetTree.product_bound (omega A) (omega A)
  obtain ⟨w,r⟩ := table s (J:=J) tab (width ht₀ A M ι₀) t
  have eq' : lookup w = J := by
    funext x v
    apply propext
    refine (r x v).trans ⟨fun q => q.2.2,?_⟩
    intro q
    obtain ⟨_,_,_,_,rfl,z,_,u,_⟩ := p.2.1.read q
    exact ⟨(p.1.ends z).2.2,k _ _ ((omega_ord _).1 _ (full _ _) _ u.within)
      (u.bounds.2.2.up (omega_ord _) (full _ _)),q⟩
  exact ⟨g,w,_,_,_,_,rfl,by rw [eq,eq'];exact p⟩

theorem result_iff : ResultBoard ht₀ M ι₀ K z ↔
    Mounted ht₀ M ι₀ K z (width ht₀ A M ι₀) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,low,tab,rfl,mt,v⟩
    exact Topped.mount s ⟨mt,v,fun _ _ t => (mt.ends t).2.2⟩ low tab
  rintro ⟨_,_,_,_,_,_,rfl,mt,v,_⟩
  exact ⟨_,_,_,_,_,_,known_table s _,known_table s _,rfl,mt,v⟩

#print axioms result_iff

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
