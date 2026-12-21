import OneYTruth.WeakTR.PortSingleLocked

/-! The visible single-root condition implies rootedness of the whole state, including its hidden forests. -/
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


theorem oneRoot_def (f₀ : Shown B Γ p) :
    Defined B Γ (fun τ => OneRoot (p τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
      (Defined.imp ((Defined.arithmetic s ((h1.comp (m2.ground B)).eq (Expr.const _ (zero A))))).neg
      (by
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (address_def s (h2.comp (m3.ground B)) (Expr.const _ (tag₁ A)) h3)))))


theorem focused_def (x₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Focused (p τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (oneRoot_def s (h3.comp (m4.ground B)))))


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Saves.focused (q : Saves b x) : Focused x := by
  obtain ⟨_,_,_,_,_,rfl,frm,_,_,_,l⟩ := q
  refine Focused.unpack.mpr ?_
  intro i w p k
  obtain ⟨_,v⟩ := l _ (frm.full.domain p) k
  exact ⟨_,(Link.address frm.words p).mp v⟩

variable (pr : Projection J D scene g h top d p₀ f l₀ e p₁ f' l₁) (pure : OneRoot f)
include pr pure

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Projection.paying (p : D i v) (ne : v ≠ zero A) :
    ∃ y, Link f' (tag₁ A) v y := by
  obtain ⟨_,u⟩ := pr.vis.word (pr.spine.ends p).1
  obtain ⟨y,m⟩ := pure _ _ u (fun t => ne ((pr.root p).mp t))
  have a : Link f (tag₁ A) i y := ⟨_,u,m⟩
  obtain ⟨_,t⟩ := pr.spine.all _
    (pr.vis.tree.ord.1 _ (pr.spine.ends p).1 _ (pr.vis.prior _ _ _ a).2)
  exact ⟨_,(pr.columns.links pr.vis pr.raw p).mpr ⟨_,a,t⟩⟩

omit [Nonempty R] in
theorem Projection.rooted : Rooted (lookup p₁) e := by
  intro v m n
  have path {z} (r : Trace (lookup p₁) v z) (h : mem z v) : ∃ j, lookup p₁ v j := by
    by_contra no
    let P w := v = w
    have wide : Wide P := fun a => Defined.arithmetic s ((Expr.const _ v).eq a)
    have eq : v = z := by
      refine r.induct s (S:=P) pr.raw.tree.inside m wide rfl ?_
      rintro _ _ _ q rfl
      exact (no ⟨_,q⟩).elim
    exact SetTree.irrefl _ (eq ▸ h)
  rcases pr.cover _ m with ⟨_,p⟩|⟨_,p⟩
  · obtain ⟨_,l⟩ := pr.paying pure p n
    exact path (pr.raw.path _ _ _ l) (pr.raw.prior _ _ _ l).2
  obtain ⟨_,t,r⟩ := p.1
  exact path r (p.after t)

#print axioms Projection.rooted
#print axioms focused_def

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
