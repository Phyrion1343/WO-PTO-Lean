import OneYTruth.WeakTR.PortPlug

/-! Uniform low formulas for real-coded segments. No arbitrary quantification over classes of words. -/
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

omit [Nonempty N] [Nonempty R] in
theorem span_def (a₀ : Shown B Γ p) (b₀ : Shown B Γ q) (i₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Span (p τ) (q τ) (l τ)) := by
  exact ((Defined.arithmetic s (a₀.mem i₀)).and
    (le_def s i₀ b₀))

theorem part_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (a₀ : Shown B Γ l) (b₀ : Shown B Γ α) (x₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Part (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact ((Defined.arithmetic s ((a₀.pair (b₀.pair x₀)).mem f₀)).and
    (span_def s a₀ b₀ i₀))

theorem pos_def (f₀ : Shown B Γ p) (i₀ : Shown B Γ q) (x₀ : Shown B Γ l) :
    Defined B Γ (fun τ => AtPos (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (part_def s (f₀.comp ((m1.trans m2).ground B)) (i₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2 (x₀.comp ((m1.trans m2).ground B))))


def Shape (a b f : Obj A) :=
  IsOrd b ∧ Le a b ∧ IsFinite f ∧
  (∀ z, mem z f → ∃ i j x, z = triple i j x ∧ Le a i ∧ mem i j ∧ Le j b) ∧
  (∀ k, Span a b k → ∃ i j x, Part f k i j x) ∧
  (∀ k z w, mem z f → mem w f → (∃ i j x, z = triple i j x ∧ Span i j k) →
    (∃ i j x, w = triple i j x ∧ Span i j k) → z = w)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem shape_iff : Shape a b f ↔ Word a b f := by
  constructor
  · rintro ⟨o,v,m,h,q,l⟩
    exact ⟨o,v,m,h,q,fun i a b x a' b' y u v =>
      triple_inj (l _ _ _ u.1 v.1 ⟨a,b,x,rfl,u.2⟩ ⟨a',b',y,rfl,v.2⟩)⟩
  intro p
  refine ⟨p.finish,p.order,p.finite,p.bounded,p.reads,?_⟩
  rintro k _ _ l m ⟨a,b,x,rfl,e⟩ ⟨a',b',y,rfl,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := p.single _ _ _ _ _ _ _ ⟨l,e⟩ ⟨m,h⟩
  rfl

theorem at_segment (z₀ : Shown B Γ p) (k₀ : Shown B Γ q) :
    Defined B Γ (fun τ => ∃ i j x, (p τ) = triple i j x ∧ Span i j (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact ((Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans m3)).ground B)).eq ((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair h3)))).and
      (span_def s (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) (k₀.comp ((m1.trans (m2.trans m3)).ground B)))))

theorem shape_def (a₀ : Shown B Γ p) (b₀ : Shown B Γ q) (f₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Shape (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.arithmetic s (b₀.ordinal))
    (Defined.and (le_def s a₀ b₀)
    (Defined.and (Defined.arithmetic s (f₀.fin))
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (f₀.comp (m1.ground B))))
        (by
          refine exObj s ?_
          intro X2 C2 π2 m2 v2 h2
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          refine exObj s ?_
          intro X4 C4 π4 m4 v4 h4
          exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans m4)).ground B)).eq ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4))))
            (Defined.and (le_def s (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)))
            (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).mem (h3.comp (m4.ground B))))
            (le_def s (h3.comp (m4.ground B)) (b₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (span_def s (a₀.comp (m5.ground B)) (b₀.comp (m5.ground B)) h5)
        (by
          refine exObj s ?_
          intro X6 C6 π6 m6 v6 h6
          refine exObj s ?_
          intro X7 C7 π7 m7 v7 h7
          refine exObj s ?_
          intro X8 C8 π8 m8 v8 h8
          exact (part_def s (f₀.comp ((m5.trans (m6.trans (m7.trans m8))).ground B)) (h5.comp ((m6.trans (m7.trans m8)).ground B)) (h6.comp ((m7.trans m8).ground B)) (h7.comp (m8.ground B)) h8))))
    (by
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (Defined.arithmetic s ((h10.comp (m11.ground B)).mem (f₀.comp ((m9.trans (m10.trans m11)).ground B))))
        (Defined.imp (Defined.arithmetic s (h11.mem (f₀.comp ((m9.trans (m10.trans m11)).ground B))))
        (Defined.imp (at_segment s (h10.comp (m11.ground B)) (h9.comp ((m10.trans m11).ground B)))
        (Defined.imp (at_segment s h11 (h9.comp ((m10.trans m11).ground B)))
        (Defined.arithmetic s ((h10.comp (m11.ground B)).eq h11))))))))))))

theorem word_low (a : Shown B Γ p) (b : Shown B Γ q) (w : Shown B Γ l) :
    Defined B Γ (fun z => Word (p z) (q z) (l z)) :=
  (shape_def s a b w).congr (fun _ => shape_iff)

#print axioms word_low
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
