import OneYTruth.WeakTR.PortMirrorLow

/-! Finite coding of a complete suffix attached to its actual parent. -/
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

def SuffixBase (h u e : Obj A) :=
  (∀ i v, Image h (zero A) i v → ¬mem v u) ∧
  ∀ v, mem v e → mem v u ∨ ∃ i, Image h (zero A) i v

def MirrorCoded (lib base u v e q w t y : Obj A) :=
  ∃ d p f l h, y = Diagram d p f l ∧ Frame d p f l ∧
    Mirrored (Image h (zero A)) lib base v d p f l e q w t ∧ SuffixBase h u e

theorem mirrorCoded_iff : MirrorCoded lib base u v e p₁ f' l₁ y ↔
    MirrorEnd lib base u v e p₁ f' l₁ y := by
  constructor
  · rintro ⟨_,_,_,_,_,rfl,frm,m,k,q⟩
    exact ⟨_,_,_,_,_,rfl,frm,m,m.low,m.single,fun b => m.ends b,m.all,
      fun b => k _ _ b,q,fun b c => m.lt b c⟩
  rintro ⟨_,_,_,_,_,rfl,frm,m,sf⟩
  obtain ⟨r,rfl⟩ := code_row s m.low m.single frm.size (fun _ _ a => (m.ends a).1)
  exact ⟨_,_,_,_,r,rfl,frm,m,fun _ _ p => sf.lower p,sf.cover⟩

theorem suffixBase_low (h₀ : Shown B Γ p) (u₀ : Shown B Γ q) (e₀ : Shown B Γ l) :
    Defined B Γ (fun τ => SuffixBase (p τ) (q τ) (l τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h₀.comp ((m1.trans m2).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp (m2.ground B))) h2))
        ((Defined.arithmetic s (h2.mem (u₀.comp ((m1.trans m2).ground B))))).neg))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s (h3.mem (e₀.comp (m3.ground B))))
        (Defined.or (Defined.arithmetic s (h3.mem (u₀.comp (m3.ground B))))
          (by
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            exact (Defined.arithmetic s ((h₀.comp ((m3.trans m4).ground B)).entry ((Expr.const _ (zero A)).pair h4) (h3.comp (m4.ground B)))))))))

theorem mirrorCoded_low (lib base : Obj A) (u₀ : Shown B Γ p) (v₀ : Shown B Γ q) (e₀ : Shown B Γ l) (q₀ : Shown B Γ α) (w₀ : Shown B Γ β) (t₀ : Shown B Γ γ) (y₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => MirrorCoded lib base (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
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
    exact (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair ((h3.comp ((m4.trans m5).ground B)).pair (h4.comp (m5.ground B)))))))
      (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)))
      (Defined.and (mirrored_low s lib base h5 (v₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (q₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (w₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)))
      (suffixBase_low s h5 (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)))))))

theorem mirrorEnd_low (lib base : Obj A) (u₀ : Shown B Γ p) (v₀ : Shown B Γ q)
    (e₀ : Shown B Γ l) (q₀ : Shown B Γ α) (w₀ : Shown B Γ β) (t₀ : Shown B Γ γ)
    (y₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => MirrorEnd lib base (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) :=
  (mirrorCoded_low s lib base u₀ v₀ e₀ q₀ w₀ t₀ y₀).congr (fun _ => mirrorCoded_iff s)

#print axioms mirrorEnd_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
