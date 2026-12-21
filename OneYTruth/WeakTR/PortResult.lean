import OneYTruth.WeakTR.PortDiagram

/-! The output of (2) for a specified list of seams in a fixed scene. -/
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

def Render (p f l x u g h t e z : Obj A) :=
  ∃ p' f' l', z = Diagram e p' f' l' ∧ Edges p g x u p' ∧
    Builds f g h t x u e f' ∧ Labels l g e l'

def Result (p f l u x j t z : Obj A) :=
  ∃ a b g e h, ListAt f u x j a t ∧ Packed x u a b g e h ∧ Render p f l x u g h t e z

variable {η : X → Obj A}

theorem render_low (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (u₀ : Shown B Γ β) (g₀ : Shown B Γ γ) (h₀ : Shown B Γ δ) (t₀ : Shown B Γ ε) (e₀ : Shown B Γ ζ) (z₀ : Shown B Γ η) :
    Defined B Γ (fun τ => Render (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans m3)).ground B)).eq ((e₀.comp ((m1.trans (m2.trans m3)).ground B)).pair ((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)))))
      (Defined.and (edges_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)))
      (Defined.and (builds_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (t₀.comp ((m1.trans (m2.trans m3)).ground B)) (x₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (e₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
      (labels_def s (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (e₀.comp ((m1.trans (m2.trans m3)).ground B)) h3)))))

theorem result_low (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) (x₀ : Shown B Γ β) (j₀ : Shown B Γ γ) (t₀ : Shown B Γ δ) (z₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Result (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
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
    exact (Defined.and (listAt_low s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (j₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)))
      (Defined.and (packed_low s (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) h5)
      (render_low s (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h3.comp ((m4.trans m5).ground B)) h5 (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h4.comp (m5.ground B)) (z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B))))))

theorem result_rel (p f l u x j : Obj A) : WRel (Result p f l u x j) :=
  fun v w => result_low s (.const _ _) (.const _ _) (.const _ _)
    (.const _ _) (.const _ _) (.const _ _) v w

theorem Input.result (p : Input f d x u j a t) (n : mem u (omega A))
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene) (v : mem f scene)
    (l : mem t₀ scene) (labels : MapOn (lookup t₀) u) (p₀ : Obj A) :
    ∃ y, Result p₀ f t₀ u x j t y ∧ mem y scene := by
  obtain ⟨b,g,e,h,f',r,z,m,_⟩ := p.realize s n cl nums v
  have k : WRel (lookup p₀) :=
    fun i j => Defined.arithmetic s ((Expr.const _ p₀).entry i j)
  obtain ⟨p',q,c⟩ := tree_graph s k r cl nums
  obtain ⟨l',i,t⟩ := data_graph s r labels cl nums l
  exact ⟨_,⟨_,_,_,_,_,p.cuts,(packed_iff s).mpr r,_,_,_,rfl,q,z,i⟩,
    cl.pair (cl.trans _ nums _ r.size) (cl.pair c (cl.pair m t))⟩

#print axioms Input.result
#print axioms result_rel
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
