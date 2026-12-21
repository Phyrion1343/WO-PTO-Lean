import OneYTruth.WeakTR.PortShadowSplit

/-! Visible moves of §3.2 once each issuance has been charged to its actual bottom parent. -/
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

def StaticTurn (d p f l y : Obj A) :=
  (∃ x m a, (x = zero A → a = zero A) ∧ Divide d p f l x m a y) ∨
    ∃ i, Bare d p l i ∧ i ≠ zero A ∧ (Erase p f l i y ∨ ∃ m, Delta p f l i m y)

def StaticMove (x y : Obj A) :=
  Framed y ∧ ∃ d p f l, x = Diagram d p f l ∧ Frame d p f l ∧ StaticTurn d p f l y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem StaticMove.unpack :
    StaticMove (Diagram d p₀ f l₀) y ↔ Framed y ∧ Frame d p₀ f l₀ ∧ StaticTurn d p₀ f l₀ y := by
  constructor
  · rintro ⟨q,_,_,_,_,eq,v⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
    exact ⟨q,v⟩
  exact fun h => ⟨h.1,_,_,_,_,rfl,h.2⟩

theorem staticTurn_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (y₀ : Shown B Γ β) :
    Defined B Γ (fun τ => StaticTurn (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.and (Defined.imp (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq (Expr.const _ (zero A))))
          (Defined.arithmetic s (h3.eq (Expr.const _ (zero A)))))
        (divide_def s (d₀.comp ((m1.trans (m2.trans m3)).ground B)) (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3 (y₀.comp ((m1.trans (m2.trans m3)).ground B)))))
    (by
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.and (bare_def s (d₀.comp (m4.ground B)) (p₀.comp (m4.ground B)) (l₀.comp (m4.ground B)) h4)
        (Defined.and ((Defined.arithmetic s (h4.eq (Expr.const _ (zero A))))).neg
        (Defined.or (erase_def s (p₀.comp (m4.ground B)) (f₀.comp (m4.ground B)) (l₀.comp (m4.ground B)) h4 (y₀.comp (m4.ground B)))
          (by
            refine exObj s ?_
            intro X5 C5 π5 m5 v5 h5
            exact (delta_def s (p₀.comp ((m4.trans m5).ground B)) (f₀.comp ((m4.trans m5).ground B)) (l₀.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) h5 (y₀.comp ((m4.trans m5).ground B)))))))))

theorem staticMove_low (A : Numbers B) : WRel (StaticMove (A:=A)) := by
  intro X Γ x y x₀ y₀
  exact (Defined.and (framed_def s y₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine exObj s ?_
      intro X4 C4 π4 m4 v4 h4
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
        (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
        (staticTurn_low s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4 (y₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))

#print axioms staticMove_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
