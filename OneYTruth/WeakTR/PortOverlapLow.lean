import OneYTruth.WeakTR.PortBook
import OneYTruth.WeakTR.Simulates

/-! Comparison of entire diagrams as a definable relation on the right and left states. -/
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


def Primary (t d r e i z : Obj A) :=
  (z = pair (formal A) (formal A) ∧ Le i d) ∨
  (z = pair (formal A) (privateName t r) ∧ Span d e i)

def Matching (L : Class₂ A) (d f g : Obj A) :=
  ∀ i w v, mem i d → lookup f i w → lookup g i v →
    ∃ c, Word (zero A) c w ∧ Word (zero A) c v ∧ Facing L w v

def Overlap (L : Class₂ A) (z y : Obj A) :=
  ∃ n p f g l, y = Diagram n p f l ∧ z = Diagram n p g l ∧
    Frame n p f l ∧ Frame n p g l ∧ Matching L n f g

omit [Nonempty N] [Nonempty R] in
theorem main_low (t₀ : Shown B Γ p) (d₀ : Shown B Γ q) (r₀ : Shown B Γ l) (e₀ : Shown B Γ α) (i₀ : Shown B Γ β) (z₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => Primary (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (z₀.eq ((Expr.const _ (formal A)).pair (Expr.const _ (formal A)))))
      (le_def s i₀ d₀))
    (Defined.and (Defined.arithmetic s (z₀.eq ((Expr.const _ (formal A)).pair ((Expr.const _ (tag₁ A)).pair (t₀.pair r₀)))))
      (span_def s d₀ e₀ i₀)))

omit [Nonempty N] [Nonempty R] in
theorem corresponds_low (b₀ : Shown B Γ p) (t₀ : Shown B Γ q) (d₀ : Shown B Γ l) (r₀ : Shown B Γ α) (e₀ : Shown B Γ β) (i₀ : Shown B Γ γ) (x₀ : Shown B Γ δ) (y₀ : Shown B Γ ε) :
    Defined B Γ (fun τ => Corresponds (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (x₀.eq (Expr.const _ (star A))))
      (Defined.and (Defined.arithmetic s (y₀.eq (Expr.const _ (formal A))))
      (le_def s i₀ d₀)))
    (Defined.or (Defined.and (Defined.or (Defined.arithmetic s (x₀.eq (Expr.const _ (formal A))))
        (Defined.arithmetic s (x₀.eq (Expr.const _ (star A)))))
      (Defined.and (Defined.arithmetic s (y₀.eq ((Expr.const _ (tag₁ A)).pair (t₀.pair r₀))))
      (span_def s d₀ e₀ i₀)))
    (Defined.and (Defined.arithmetic s (x₀.eq (Expr.const _ (star A))))
      (Defined.and (Defined.arithmetic s (y₀.eq ((Expr.const _ (tag₁ A)).pair (t₀.pair (Expr.const _ (zero A))))))
      (le_def s i₀ b₀)))))

theorem change_low (b₀ : Shown B Γ p) (t₀ : Shown B Γ q) (d₀ : Shown B Γ l) (r₀ : Shown B Γ α) (e₀ : Shown B Γ β) (i₀ : Shown B Γ γ) (z₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Change (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))
      (corresponds_low s (b₀.comp ((m1.trans m2).ground B)) (t₀.comp ((m1.trans m2).ground B)) (d₀.comp ((m1.trans m2).ground B)) (r₀.comp ((m1.trans m2).ground B)) (e₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)))

theorem facing_low (ll : WRel L) (f₀ : Shown B Γ p) (g₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Facing L (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (Defined.arithmetic s (((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)).mem (g₀.comp ((m1.trans (m2.trans m3)).ground B))))
      (Defined.or (Defined.arithmetic s (((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)).mem (f₀.comp ((m1.trans (m2.trans m3)).ground B))))
        (by
          refine allObj s ?_
          intro X4 C4 π4 m4 v4 h4
          exact (Defined.imp (span_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) h4)
            (by
              refine exObj s ?_
              intro X5 C5 π5 m5 v5 h5
              exact (Defined.and (pos_def s (f₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h4.comp (m5.ground B)) h5)
                (ll (h4.comp (m5.ground B)) (h5.pair (h3.comp ((m4.trans m5).ground B)))))))))))

theorem matching_low (ll : WRel L) (d₀ : Shown B Γ p) (f₀ : Shown B Γ q) (g₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Matching L (p τ) (q τ) (l τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine allObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.imp (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).mem (d₀.comp ((m1.trans (m2.trans m3)).ground B))))
      (Defined.imp (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B))))
      (Defined.imp (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h1.comp ((m2.trans m3).ground B)) h3))
      (by
        refine exObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.and (word_low s (Expr.const _ (zero A)) h4 (h2.comp ((m3.trans m4).ground B)))
          (Defined.and (word_low s (Expr.const _ (zero A)) h4 (h3.comp (m4.ground B)))
          (facing_low s ll (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B))))))))))

theorem overlap_low (ll : WRel L) (z₀ : Shown B Γ p) (y₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Overlap L (p τ) (q τ)) := by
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
    exact (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair ((h3.comp ((m4.trans m5).ground B)).pair h5)))))
      (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)).pair ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair ((h4.comp (m5.ground B)).pair h5)))))
      (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) h5)
      (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h4.comp (m5.ground B)) h5)
      (matching_low s ll (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B))))))))


theorem overlap_wide (ll : WRel L) (off : OffReal L) :
    WRel (fun z y => AlignedState L y z) := by
  intro X Γ x y u v
  refine (overlap_low s (L:=L) ll u v).congr fun i => ?_
  constructor
  · rintro ⟨_,_,_,_,_,a,b,c,d,m⟩
    exact ⟨_,_,_,_,_,a,b,c,d,off,c.full,d.full,fun p q => m _ _ _ (c.full.domain p) p q⟩
  rintro ⟨_,_,_,_,_,a,b,c,d,m⟩
  exact ⟨_,_,_,_,_,a,b,c,d,fun _ _ _ _ p q => m.pair p q⟩

#print axioms overlap_wide
#print axioms overlap_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
