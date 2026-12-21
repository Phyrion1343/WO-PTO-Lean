import OneYTruth.WeakTR.PortShadow

/-! Definability of the visible forest and its history charges. -/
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

variable {arity : Obj A}

theorem hides_low (lib arity : Obj A) (r₀ : Shown B Γ p) (p₀ : Shown B Γ q) (i₀ : Shown B Γ l) (u₀ : Shown B Γ α) (e₀ : Shown B Γ β) (q₀ : Shown B Γ γ) (w₀ : Shown B Γ δ) (t₀ : Shown B Γ ε) (y₀ : Shown B Γ ζ) :
    Defined B Γ (fun τ => Hides (Image (p τ) (zero A)) lib arity (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ)) := by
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
      (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B))))
      (Defined.and (mirrored_low s lib arity h5 (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h2.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)) (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (q₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (w₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)))
      (by
        refine allObj s ?_
        intro X6 C6 π6 m6 v6 h6
        exact (Defined.iff (by
            refine exObj s ?_
            intro X7 C7 π7 m7 v7 h7
            exact (Defined.arithmetic s ((h5.comp ((m6.trans m7).ground B)).entry ((Expr.const _ (zero A)).pair h7) (h6.comp (m7.ground B)))))
          (Defined.and (Defined.arithmetic s (h6.mem (e₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B))))
            (hidden_low s (r₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (p₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (q₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (i₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) h6)))))))))

variable {η ι θ χ μ ν ξ : X → Obj A}

def ShadowTest (lib arity : Obj A) (J : Class₂ A) (scene g h a r d p f l e q w t : Obj A) :=
  Frame d p f l ∧ Frame e q w t ∧ Spine (Image r (zero A)) d p e q ∧
  (∀ v, mem v e → (∃ i, Image r (zero A) i v) ∨ ∃ i, Hidden (Image r (zero A)) p q i v) ∧
  (∀ i v x y, Image r (zero A) i v → lookup f i x → lookup w v y →
    Transport Eq (Image r (zero A)) x y) ∧
  (∀ i v k, Image r (zero A) i v → Kind t v k → Kind l i k) ∧
  ∀ i v m n, Image r (zero A) i v → MarkAt t v m → MarkAt l i n →
    Voucher lib arity J (Image r (zero A)) scene g h a p i v e q w t m n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem shadow_iff : ShadowTest lib arity J scene g h a r d p₀ f l₀ e p₁ f' l₁ ↔
    Shadow lib arity J (Image r (zero A)) scene g h a d p₀ f l₀ e p₁ f' l₁ := by
  constructor
  · rintro ⟨v,b,c,z,y,t,n⟩
    exact ⟨v,b,c,z,fun a b c => y _ _ _ _ a b c,fun a b => t _ _ _ a b,
      fun a b c => n _ _ _ _ a b c⟩
  intro p
  exact ⟨p.vis,p.raw,p.spine,p.cover,fun _ _ _ _ a b c => p.word a b c,
    fun _ _ _ a b => p.kind a b,fun _ _ _ _ a b c => p.charge a b c⟩

theorem voucher_low (k : WRel J) (lib arity scene g h a : Obj A) (r₀ : Shown B Γ p) (p₀ : Shown B Γ q) (i₀ : Shown B Γ l) (u₀ : Shown B Γ α) (e₀ : Shown B Γ β) (q₀ : Shown B Γ γ) (w₀ : Shown B Γ δ) (t₀ : Shown B Γ ε) (m₀ : Shown B Γ ζ) (n₀ : Shown B Γ η) :
    Defined B Γ (fun τ => Voucher lib arity J (Image (p τ) (zero A)) scene g h a (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (m₀.eq n₀))
      (by
        refine allObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (Defined.imp (Defined.arithmetic s (h1.mem (e₀.comp (m1.ground B))))
          ((hidden_low s (r₀.comp (m1.ground B)) (p₀.comp (m1.ground B)) (q₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1)).neg)))
    (by
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (hides_low s lib arity (r₀.comp (m2.ground B)) (p₀.comp (m2.ground B)) (i₀.comp (m2.ground B)) (u₀.comp (m2.ground B)) (e₀.comp (m2.ground B)) (q₀.comp (m2.ground B)) (w₀.comp (m2.ground B)) (t₀.comp (m2.ground B)) h2)
        (bill_low s (J:=J) k scene g h a h2 (m₀.comp (m2.ground B)) (n₀.comp (m2.ground B))))))

theorem shadow_test_low (k : WRel J) (lib arity scene g h a : Obj A) (r₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (e₀ : Shown B Γ γ) (q₀ : Shown B Γ δ) (w₀ : Shown B Γ ε) (t₀ : Shown B Γ ζ) :
    Defined B Γ (fun τ => ShadowTest lib arity J scene g h a (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ)) := by
  exact (Defined.and (frame_low s d₀ p₀ f₀ l₀)
    (Defined.and (frame_low s e₀ q₀ w₀ t₀)
    (Defined.and (spine_low s r₀ d₀ p₀ e₀ q₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (e₀.comp (m1.ground B))))
        (Defined.or (by
            refine exObj s ?_
            intro X2 C2 π2 m2 v2 h2
            exact (Defined.arithmetic s ((r₀.comp ((m1.trans m2).ground B)).entry ((Expr.const _ (zero A)).pair h2) (h1.comp (m2.ground B)))))
          (by
            refine exObj s ?_
            intro X3 C3 π3 m3 v3 h3
            exact (hidden_low s (r₀.comp ((m1.trans m3).ground B)) (p₀.comp ((m1.trans m3).ground B)) (q₀.comp ((m1.trans m3).ground B)) h3 (h1.comp (m3.ground B)))))))
    (Defined.and (by
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).entry ((Expr.const _ (zero A)).pair (h4.comp ((m5.trans (m6.trans m7)).ground B))) (h5.comp ((m6.trans m7).ground B))))
        (Defined.imp (Defined.arithmetic s ((f₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).entry (h4.comp ((m5.trans (m6.trans m7)).ground B)) (h6.comp (m7.ground B))))
        (Defined.imp (Defined.arithmetic s ((w₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)).entry (h5.comp ((m6.trans m7).ground B)) h7))
        (shift_low s (r₀.comp ((m4.trans (m5.trans (m6.trans m7))).ground B)) (Expr.const _ (zero A)) (h6.comp (m7.ground B)) h7)))))
    (Defined.and (by
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m8.trans (m9.trans m10)).ground B)).entry ((Expr.const _ (zero A)).pair (h8.comp ((m9.trans m10).ground B))) (h9.comp (m10.ground B))))
        (Defined.imp (kind_def s (t₀.comp ((m8.trans (m9.trans m10)).ground B)) (h9.comp (m10.ground B)) h10)
        (kind_def s (l₀.comp ((m8.trans (m9.trans m10)).ground B)) (h8.comp ((m9.trans m10).ground B)) h10))))
    (by
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      refine allObj s ?_
      intro X12 C12 π12 m12 v12 h12
      refine allObj s ?_
      intro X13 C13 π13 m13 v13 h13
      refine allObj s ?_
      intro X14 C14 π14 m14 v14 h14
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)).entry ((Expr.const _ (zero A)).pair (h11.comp ((m12.trans (m13.trans m14)).ground B))) (h12.comp ((m13.trans m14).ground B))))
        (Defined.imp (markAt_def s (t₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (h12.comp ((m13.trans m14).ground B)) (h13.comp (m14.ground B)))
        (Defined.imp (markAt_def s (l₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (h11.comp ((m12.trans (m13.trans m14)).ground B)) h14)
        (voucher_low s (J:=J) k lib arity scene g h a (r₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (p₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (h11.comp ((m12.trans (m13.trans m14)).ground B)) (h12.comp ((m13.trans m14).ground B)) (e₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (q₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (w₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (t₀.comp ((m11.trans (m12.trans (m13.trans m14))).ground B)) (h13.comp (m14.ground B)) h14)))))))))))

theorem shadowed_test_low (k : WRel J) (lib arity scene g h a : Obj A) (x₀ : Shown B Γ p) (y₀ : Shown B Γ q) :
    Defined B Γ (fun τ => ∃ d p' f l' e q' w t r, (p τ) = Diagram e q' w t ∧ (q τ) = Diagram d p' f l' ∧ ShadowTest lib arity J scene g h a r d p' f l' e q' w t) := by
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
    refine exObj s ?_
    intro X8 C8 π8 m8 v8 h8
    refine exObj s ?_
    intro X9 C9 π9 m9 v9 h9
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9)))))))).ground B)).eq ((h5.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)).pair ((h6.comp ((m7.trans (m8.trans m9)).ground B)).pair ((h7.comp ((m8.trans m9).ground B)).pair (h8.comp (m9.ground B)))))))
      (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9)))))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9))))))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9)))))).ground B)).pair ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9))))).ground B)).pair (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans m9)))).ground B)))))))
      (shadow_test_low s (J:=J) k lib arity scene g h a h9 (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9))))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9)))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans m9))))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans m9)))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans m9))).ground B)) (h6.comp ((m7.trans (m8.trans m9)).ground B)) (h7.comp ((m8.trans m9).ground B)) (h8.comp (m9.ground B))))))


theorem shadowed_low (k : WRel J) (lib arity scene g h a : Obj A) :
    WRel (Shadowed lib arity J scene g h a) := by
  intro X Γ x y u v
  exact (shadowed_test_low s k lib arity scene g h a u v).congr
    (by intro τ; simp only [Shadowed,shadow_iff])

#print axioms shadowed_low

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
