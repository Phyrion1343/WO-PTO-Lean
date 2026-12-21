import OneYTruth.WeakTR.PortAnswers

/-! A single table read. Decoding checks only the syntax of the selected forest and makes no recursive call. -/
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


def CeilingAt (t b : Obj A) :=
  (∃ m r y, lookup t (triple m r b) y) ∧
  ∀ m r j y, lookup t (triple m r j) y → Le j b

def Decode (d u y : Obj A) :=
  ∃ t, (u = installed t (pair (tag₂ A) y) ∧ IsTemplate d y) ∨
    (∃ r x b, u = installed t (replyA r x) ∧ WordAt b d r b ∧ mem r b ∧
      CeilingAt t b ∧ Saves b x ∧ MakeA t b d r x y) ∨
    (∃ r e x, u = installed t (replyB r e x) ∧ WordAt e d r e ∧ MakeB t d r e x y)

def Endorsed (J : Class₂ A) (d u : Obj A) := ∀ v, Decode d u v → J d v
def PrivateAt (w j m v : Obj A) := ∃ u, Read w j m u ∧ Decode m u v
def Offers (w j m : Obj A) :=
  (AtPos w j (formal A) ∨ AtPos w j (star A)) ∧
    mem (zero A) m ∧ mem m j ∧ ∀ i x, Address w i x → Le i m
def Guards (w : Obj A) := Initial w ∧ UnsealedFirst w

theorem ceilingAt_def (t₀ : Shown B Γ p) (b₀ : Shown B Γ q) :
    Defined B Γ (fun τ => CeilingAt (p τ) (q τ)) := by
  exact (Defined.and (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine exObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.arithmetic s ((t₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((h1.comp ((m2.trans m3).ground B)).pair ((h2.comp (m3.ground B)).pair (b₀.comp ((m1.trans (m2.trans m3)).ground B)))) h3)))
    (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      exact (Defined.imp (Defined.arithmetic s ((t₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).entry ((h4.comp ((m5.trans (m6.trans m7)).ground B)).pair ((h5.comp ((m6.trans m7).ground B)).pair (h6.comp (m7.ground B)))) h7))
        (le_def s (h6.comp (m7.ground B)) (b₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B))))))

theorem decode_def (d₀ : Shown B Γ p) (u₀ : Shown B Γ q) (y₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Decode (p τ) (q τ) (l τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.or (Defined.and (Defined.arithmetic s ((u₀.comp (m1.ground B)).eq (h1.pair ((Expr.const _ (tag₂ A)).pair (y₀.comp (m1.ground B))))))
        (isTemplate_def s (d₀.comp (m1.ground B)) (y₀.comp (m1.ground B))))
      (Defined.or (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        refine exObj s ?_
        intro X4 C4 π4 m4 v4 h4
        exact (Defined.and (Defined.arithmetic s ((u₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((Expr.const _ (tag₀ A)).pair ((h2.comp ((m3.trans m4).ground B)).pair (h3.comp (m4.ground B)))))))
          (Defined.and (wordAt_low s h4 (d₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) h4)
          (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).mem h4))
          (Defined.and (ceilingAt_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4)
          (Defined.and (saves_def s h4 (h3.comp (m4.ground B)))
          (makeA_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4 (d₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) (y₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))))))
      (by
        refine exObj s ?_
        intro X5 C5 π5 m5 v5 h5
        refine exObj s ?_
        intro X6 C6 π6 m6 v6 h6
        refine exObj s ?_
        intro X7 C7 π7 m7 v7 h7
        exact (Defined.and (Defined.arithmetic s ((u₀.comp ((m1.trans (m5.trans (m6.trans m7))).ground B)).eq ((h1.comp ((m5.trans (m6.trans m7)).ground B)).pair ((Expr.const _ (tag₁ A)).pair ((h5.comp ((m6.trans m7).ground B)).pair ((h6.comp (m7.ground B)).pair h7))))))
          (Defined.and (wordAt_low s (h6.comp (m7.ground B)) (d₀.comp ((m1.trans (m5.trans (m6.trans m7))).ground B)) (h5.comp ((m6.trans m7).ground B)) (h6.comp (m7.ground B)))
          (makeB_def s (h1.comp ((m5.trans (m6.trans m7)).ground B)) (d₀.comp ((m1.trans (m5.trans (m6.trans m7))).ground B)) (h5.comp ((m6.trans m7).ground B)) (h6.comp (m7.ground B)) h7 (y₀.comp ((m1.trans (m5.trans (m6.trans m7))).ground B)))))))))

theorem endorsed_def (j₀ : WRel J) (d₀ : Shown B Γ p) (u₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Endorsed J (p τ) (q τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.imp (decode_def s (d₀.comp (m1.ground B)) (u₀.comp (m1.ground B)) h1)
      (j₀ (d₀.comp (m1.ground B)) h1)))

theorem privateAt_def (w₀ : Shown B Γ p) (j₀ : Shown B Γ q) (m₀ : Shown B Γ l) (v₀ : Shown B Γ α) :
    Defined B Γ (fun τ => PrivateAt (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.and (read_def s (w₀.comp (m1.ground B)) (j₀.comp (m1.ground B)) (m₀.comp (m1.ground B)) h1)
      (decode_def s (m₀.comp (m1.ground B)) h1 (v₀.comp (m1.ground B)))))

theorem offers_def (w₀ : Shown B Γ p) (j₀ : Shown B Γ q) (m₀ : Shown B Γ l) :
    Defined B Γ (fun τ => Offers (p τ) (q τ) (l τ)) := by
  exact (Defined.and (Defined.or (pos_def s w₀ j₀ (Expr.const _ (formal A)))
      (pos_def s w₀ j₀ (Expr.const _ (star A))))
    (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem m₀))
    (Defined.and (Defined.arithmetic s (m₀.mem j₀))
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (address_def s (w₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
        (le_def s (h1.comp (m2.ground B)) (m₀.comp ((m1.trans m2).ground B))))))))

theorem guards_def (w₀ : Shown B Γ p) :
    Defined B Γ (fun τ => Guards (p τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (address_def s (w₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3)
        (Defined.imp (span_def s (Expr.const _ (zero A)) (h2.comp (m3.ground B)) (h1.comp ((m2.trans m3).ground B)))
        (by
          refine exObj s ?_
          intro X4 C4 π4 m4 v4 h4
          exact (address_def s (w₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4)))))
    (by
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      exact (Defined.imp (part_def s (w₀.comp ((m5.trans (m6.trans (m7.trans (m8.trans m9)))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) (h7.comp ((m8.trans m9).ground B)) ((Expr.const _ (tag₁ A)).pair ((h8.comp (m9.ground B)).pair h9)))
        (Defined.arithmetic s ((Expr.const _ (zero A)).mem (h6.comp ((m7.trans (m8.trans m9)).ground B)))))))


theorem endorsed (w : WRel J) : WRel (Endorsed J) := fun a b => endorsed_def s w a b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Decode.valid (p : Decode d u y) : IsTemplate d y := by
  rcases p with ⟨_,⟨_,h⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,h,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_,h,_⟩⟩
  · exact h
  · exact ⟨_,_,_,_,rfl,h⟩
  · exact ⟨_,_,_,_,rfl,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Offers.external (p : Offers w j m) (q : J m v) : External J w j m v :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem External.offers (p : External J w j m v) : Offers w j m :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩

#print axioms guards_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
