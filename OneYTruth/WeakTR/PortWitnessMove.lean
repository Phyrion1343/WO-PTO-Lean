import OneYTruth.WeakTR.PortMirrorIssue

/-! Retaining the intermediate answer for clause (C) of §2.2. -/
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

/-- Retain the actual template used in a call. Non-calls leave this coordinate free. -/
def AnswerAt (J : Class₂ A) (a p f l u z y : Obj A) :=
  Awake (tag₁ A) f u ∧ ∃ w j m, lookup f u w ∧ Guards w ∧ MayRead f l u j ∧
    Tender J a w j m y ∧ Install p f l u m y z

def TurnAt (J : Class₂ A) (a d p f l z y : Obj A) :=
  SplitMove (tag₁ A) d p f l z ∨ ∃ u, Bare d p l u ∧ u ≠ zero A ∧
    (BareMove (tag₁ A) d p f l u z ∨ AnswerAt J a p f l u z y)

def WithAnswer (J : Class₂ A) (a x z y : Obj A) :=
  Framed z ∧ ∃ d p f l, x = Diagram d p f l ∧ Frame d p f l ∧ TurnAt J a d p f l z y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WithAnswer.forget (v : WithAnswer J a x z y) : LockedPlay J a x z := by
  obtain ⟨fr,d,p,f,l,rfl,r,t⟩ := v
  refine ⟨fr,d,p,f,l,rfl,r,?_⟩
  rcases t with t | ⟨u,b,n,e | ⟨aw,w,j,m,k,g,h,c,i⟩⟩
  · exact .inl t
  · exact .inr ⟨u,b,fun h => n h.2,.inl e⟩
  exact .inr ⟨u,b,fun h => n h.2,.inr ⟨aw,w,j,m,y,k,g,h,c,i⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem LockedPlay.answer (v : LockedPlay J a x z) : ∃ y, WithAnswer J a x z y := by
  obtain ⟨fr,d,p,f,l,rfl,r,t⟩ := v
  rcases t with t | ⟨u,b,n,e | ⟨aw,w,j,m,y,k,g,h,c,i⟩⟩
  · exact ⟨zero A,fr,d,p,f,l,rfl,r,.inl t⟩
  · exact ⟨zero A,fr,d,p,f,l,rfl,r,.inr ⟨u,b,fun h => n ⟨rfl,h⟩,.inl e⟩⟩
  exact ⟨y,fr,d,p,f,l,rfl,r,.inr ⟨u,b,fun h => n ⟨rfl,h⟩,.inr ⟨aw,w,j,m,k,g,h,c,i⟩⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WithAnswer.unpack (v : WithAnswer J a (Diagram d p₀ f l₀) z y) :
    Framed z ∧ Frame d p₀ f l₀ ∧ TurnAt J a d p₀ f l₀ z y := by
  obtain ⟨fr,_,_,_,_,e,t⟩ := v
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
  exact ⟨fr,t⟩

theorem answerAt_low (hh : WRel J) (a₀ : Shown B Γ p) (p₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (u₀ : Shown B Γ β) (z₀ : Shown B Γ γ) (y₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => AnswerAt J (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (awake_def s (Expr.const _ (tag₁ A)) f₀ u₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B))))
        (Defined.and (guards_def s (h1.comp ((m2.trans m3).ground B)))
        (Defined.and (may_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)))
        (Defined.and (Defined.or (privateAt_def s (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) h3 (y₀.comp ((m1.trans (m2.trans m3)).ground B)))
          (Defined.and (le_def s (h2.comp (m3.ground B)) (a₀.comp ((m1.trans (m2.trans m3)).ground B)))
            (Defined.and (Defined.or (pos_def s (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) (Expr.const _ (formal A)))
              (pos_def s (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) (Expr.const _ (star A))))
            (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem h3))
            (Defined.and (Defined.arithmetic s (h3.mem (h2.comp (m3.ground B))))
            (Defined.and (by
              refine allObj s ?_
              intro X4 C4 π4 m4 v4 h4
              refine allObj s ?_
              intro X5 C5 π5 m5 v5 h5
              exact (Defined.imp (address_def s (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h4.comp (m5.ground B)) h5)
                (le_def s (h4.comp (m5.ground B)) (h3.comp ((m4.trans m5).ground B)))))
            (hh h3 (y₀.comp ((m1.trans (m2.trans m3)).ground B)))))))))
        (install_def s (p₀.comp ((m1.trans (m2.trans m3)).ground B)) (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (l₀.comp ((m1.trans (m2.trans m3)).ground B)) (u₀.comp ((m1.trans (m2.trans m3)).ground B)) h3 (y₀.comp ((m1.trans (m2.trans m3)).ground B)) (z₀.comp ((m1.trans (m2.trans m3)).ground B)))))))))

theorem turnAt_low (hh : WRel J) (a₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (z₀ : Shown B Γ γ) (y₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => TurnAt J (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.or (splitMove_def s (Expr.const _ (tag₁ A)) d₀ p₀ f₀ l₀ z₀)
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.and (bare_def s (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1)
        (Defined.and ((Defined.arithmetic s (h1.eq (Expr.const _ (zero A))))).neg
        (Defined.or (bareMove_def s (Expr.const _ (tag₁ A)) (d₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)))
          (answerAt_low s hh (a₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (f₀.comp (m1.ground B)) (l₀.comp (m1.ground B)) h1 (z₀.comp (m1.ground B)) (y₀.comp (m1.ground B))))))))

theorem withAnswer_low (hh : WRel J) (a₀ : Shown B Γ p) (x₀ : Shown B Γ q) (z₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => WithAnswer J (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (framed_def s z₀)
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
        (turnAt_low s hh (a₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4 (z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (y₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))

#print axioms withAnswer_low
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
