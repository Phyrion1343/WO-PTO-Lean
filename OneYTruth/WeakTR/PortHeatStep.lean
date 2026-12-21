import OneYTruth.WeakTR.PortHotGraph

/-! A hot move before the final admissibility check. The copy count is positive. -/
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


def HotRender (p f l c x u a z : Obj A) :=
  ∃ b g e h q w v, z = Diagram e q w v ∧ Packed x u a b g e h ∧
    Edges p g x u q ∧ HotWords f l c g h x e w ∧ Labels l g e v

def HeatStep (d p f l u x c z : Obj A) :=
  Firing d p f l u x c ∧ ∃ a, mem (zero A) a ∧ HotRender p f l c x u a z

theorem hotRender_def (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (c₀ : Shown B Γ α) (x₀ : Shown B Γ β) (u₀ : Shown B Γ γ) (a₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => HotRender (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    refine exObj s ?_
    intro X7 C7 π7 m7 v7 h7
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)).eq ((h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).pair ((h5.comp ((m6.trans m7).ground B)).pair ((h6.comp (m7.ground B)).pair h7)))))
      (Defined.and (packed_low s (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)))
      (Defined.and (edges_def s (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h5.comp ((m6.trans m7).ground B)))
      (Defined.and (hotWords_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (c₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h4.comp ((m5.trans (m6.trans m7)).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (h6.comp (m7.ground B)))
      (labels_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans m7)))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans m7)))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) h7))))))

theorem heatStep_def (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (u₀ : Shown B Γ β) (x₀ : Shown B Γ γ) (c₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => HeatStep (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.and (firing_def s d₀ p₀ f₀ l₀ u₀ x₀ c₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem h1))
        (hotRender_def s (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) (c₀.comp (m1.ground B)) (x₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B))))))

theorem framed_def (y₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Framed (p τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (frame_low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)))


theorem heat_realize (frm : Frame d p₀ f l₀) (fire : Firing d p₀ f l₀ u x c)
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene) (k : mem l₀ scene)
    (v : mem a (omega A)) : ∃ z, HotRender p₀ f l₀ c x u a z ∧
      ∃ e p' f' l', z = Diagram e p' f' l' ∧ Tables e p' f' l' := by
  have n := fire.1.1.1
  obtain ⟨_,_,_,b⟩ := layout s ((omega_ord _).1 _ frm.size _ n) v
    (frm.prior _ _ _ (fire.payment frm)).2
  obtain ⟨_,r⟩ := b.addresses s
  obtain ⟨_,p,_⟩ := tree_graph s frm.tree.low r cl nums
  obtain ⟨_,l,_⟩ := data_graph s r (frm.data.restrict frm.tree.ord n) cl nums k
  obtain ⟨_,w⟩ := fire.graph s frm r
  exact ⟨_,⟨_,_,_,_,_,_,_,rfl,(packed_iff s).mpr r,p,w,l⟩,
    _,_,_,_,rfl,w.tables s frm fire r p l⟩

#print axioms heat_realize
#print axioms framed_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
