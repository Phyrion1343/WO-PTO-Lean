import OneYTruth.WeakTR.PortStarSteps

/-! Surviving physical stars always have an available boundary for a one-step private lookup. -/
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

variable (base₀ : StarBases f) (frm : Frame d p₀ f l₀)
include base₀ frm

theorem BareMove.based {o : Obj A} (r : BareMove o d p₀ f l₀ u z) : Based z := by
  rcases r with ⟨_,_,_,rfl,_,p,_⟩|⟨_,_,_,_,_,l,_,_,_,v⟩|⟨_,_,h⟩|⟨_,_,_,_,_,_,rfl,_,p,_⟩
  · exact Based.at_diagram.mpr fun _ _ m => base₀ _ _ (p.get.mp m).2
  · obtain ⟨_,_,_,_,_,cuts,m,_,_,_,rfl,_,b,_⟩ := v
    have a := (packed_iff s).mp m
    apply Based.at_diagram.mpr
    intro i z t
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact Column.based s base₀ frm a (frm.input l cuts) n k y
  · obtain ⟨fire,_,_,_,_,_,_,_,_,_,rfl,m,_,b,_⟩ := h
    apply Based.at_diagram.mpr
    intro i z t
    obtain ⟨_,_,_,g,y⟩ := (Exact.get b).mp t
    have a := (packed_iff s).mp m
    obtain ⟨n,k,_⟩ := a.coordinates g
    exact HotColumn.based s base₀ frm fire a n k y
  exact Based.at_diagram.mpr fun _ _ m => base₀ _ _ (p.get.mp m).2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Act.based {o : Obj A} (r : Act J o a p₀ f l₀ u z) :
    Based z := by
  obtain ⟨v,_,_,_,_,x,_,j,l,_,_,_,_,_,_,_,_,_,_,_,q,t,h,rfl,_,_,y⟩ := r
  obtain rfl := frm.full.single h x
  obtain ⟨_,_,b⟩ := frm.words.2 _ _ h
  have lim := Le.down (l.position b).2 b.finish l.bound
  apply Based.at_diagram.mpr
  intro i z p
  rcases ((Exact.get y).mp p).2 with ⟨_,k⟩|⟨_,_,_,k,u⟩
  · exact base₀ _ _ k
  exact u.based (base₀ _ _ h) b (.inl lim) (graft_defined q (scale_iff.mp t) k)


omit base₀ frm

theorem Based.step {o : Obj A} (p : Based y) (t : RunMove J o a y z) : Based z := by
  obtain ⟨_,_,_,_,rfl,h⟩ := p
  obtain ⟨_,frm,v⟩ := RunMove.unpack.mp t
  rcases v with ⟨_,_,_,_,k⟩|⟨_,_,_,k|k⟩
  · exact k.based s h frm
  · exact k.based s h frm
  exact k.based h frm

theorem starBases_low (f₀ : Shown B Γ p) :
    Defined B Γ (fun τ => StarBases (p τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
      (starBase_low s h2)))

theorem based_low (z₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Based (p τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (starBases_low s (h3.comp (m4.ground B)))))

#print axioms Based.step

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
