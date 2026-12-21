import OneYTruth.WeakTR.PortSeparate

/-! The ordered sum with a fixed prefix is available to the internal dependent choice argument. -/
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

variable {η ι θ χ μ ν ξ : X → Obj A}

def KeepTest (p f l u q w t : Obj A) :=
  ∀ i y, mem i u → (lookup q i y ↔ lookup p i y) ∧ (lookup w i y ↔ lookup f i y) ∧
    (lookup t i y ↔ lookup l i y)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem keep_iff : KeepTest p₀ f l₀ u p₁ f' l₁ ↔ Preserved p₀ f l₀ u p₁ f' l₁ := by
  exact ⟨fun y => ⟨fun t => (y _ _ t).1,fun t => (y _ _ t).2.1,fun t => (y _ _ t).2.2⟩,
    fun y _ _ t => ⟨y.parent t,y.word t,y.label t⟩⟩

def SeparateTest (r u d p f l e q w t : Obj A) :=
  Spine (Image r (zero A)) d p e q ∧
  (∀ i v, Image r (zero A) i v → ¬mem v u) ∧
  (∀ v, mem v e → mem v u ∨ ∃ i, Image r (zero A) i v) ∧
  (∀ i v z, Image r (zero A) i v → lookup l i z → lookup t v z) ∧
  ∀ i v x y, Image r (zero A) i v → lookup f i x → lookup w v y →
    Transport Eq (Image r (zero A)) x y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem separate_iff : SeparateTest r u d p₀ f l₀ e p₁ f' l₁ ↔
    Separate (Image r (zero A)) u d p₀ f l₀ e p₁ f' l₁ := by
  constructor
  · rintro ⟨p,k,m,n,b⟩
    exact ⟨⟨p.low,p.single,fun t => p.ends t,p.all,fun t => k _ _ t,m,fun x y => p.lt x y⟩,
      p,fun t l => n _ _ _ t l,fun t l j => b _ _ _ _ t l j⟩
  intro p
  exact ⟨p.spine,fun _ _ t => p.suffix.lower t,p.suffix.cover,fun _ _ _ t l => p.label t l,
    fun _ _ _ _ t l j => p.word t l j⟩

theorem keep_low (p₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) (q₀ : Shown B Γ β) (w₀ : Shown B Γ γ) (t₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => KeepTest (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (u₀.comp ((m1.trans m2).ground B))))
      (Defined.and (Defined.iff (Defined.arithmetic s ((q₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
          (Defined.arithmetic s ((p₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2)))
        (Defined.and (Defined.iff (Defined.arithmetic s ((w₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
          (Defined.arithmetic s ((f₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2)))
        (Defined.iff (Defined.arithmetic s ((t₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
          (Defined.arithmetic s ((l₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2)))))))

theorem separate_test_low (r₀ : Shown B Γ p) (u₀ : Shown B Γ q) (d₀ : Shown B Γ l) (p₀ : Shown B Γ α) (f₀ : Shown B Γ β) (l₀ : Shown B Γ γ) (e₀ : Shown B Γ δ) (q₀ : Shown B Γ ε) (w₀ : Shown B Γ ζ) (t₀ : Shown B Γ η) :
    Defined B Γ (fun τ => SeparateTest (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) := by
  exact (Defined.and (spine_low s r₀ d₀ p₀ e₀ q₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m1.trans m2).ground B)).entry ((Expr.const _ (zero A)).pair (h1.comp (m2.ground B))) h2))
        ((Defined.arithmetic s (h2.mem (u₀.comp ((m1.trans m2).ground B))))).neg))
    (Defined.and (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s (h3.mem (e₀.comp (m3.ground B))))
        (Defined.or (Defined.arithmetic s (h3.mem (u₀.comp (m3.ground B))))
          (by
            refine exObj s ?_
            intro X4 C4 π4 m4 v4 h4
            exact (Defined.arithmetic s ((r₀.comp ((m3.trans m4).ground B)).entry ((Expr.const _ (zero A)).pair h4) (h3.comp (m4.ground B))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m5.trans (m6.trans m7)).ground B)).entry ((Expr.const _ (zero A)).pair (h5.comp ((m6.trans m7).ground B))) (h6.comp (m7.ground B))))
        (Defined.imp (Defined.arithmetic s ((l₀.comp ((m5.trans (m6.trans m7)).ground B)).entry (h5.comp ((m6.trans m7).ground B)) h7))
        (Defined.arithmetic s ((t₀.comp ((m5.trans (m6.trans m7)).ground B)).entry (h6.comp (m7.ground B)) h7)))))
    (by
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (Defined.arithmetic s ((r₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry ((Expr.const _ (zero A)).pair (h8.comp ((m9.trans (m10.trans m11)).ground B))) (h9.comp ((m10.trans m11).ground B))))
        (Defined.imp (Defined.arithmetic s ((f₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry (h8.comp ((m9.trans (m10.trans m11)).ground B)) (h10.comp (m11.ground B))))
        (Defined.imp (Defined.arithmetic s ((w₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)).entry (h9.comp ((m10.trans m11).ground B)) h11))
        (shift_low s (r₀.comp ((m8.trans (m9.trans (m10.trans m11))).ground B)) (Expr.const _ (zero A)) (h10.comp (m11.ground B)) h11)))))))))

theorem sum_test_low (x₀ : Shown B Γ p) (y₀ : Shown B Γ q) (z₀ : Shown B Γ l) :
    Defined B Γ (fun τ => ∃ u P F L d r w t e Q g h b, (p τ) = Diagram u P F L ∧ (q τ) = Diagram d r w t ∧ (l τ) = Diagram e Q g h ∧ Frame u P F L ∧ Frame d r w t ∧ Frame e Q g h ∧ Le u e ∧ KeepTest P F L u Q g h ∧ SeparateTest b u d r w t e Q g h) := by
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
    refine exObj s ?_
    intro X10 C10 π10 m10 v10 h10
    refine exObj s ?_
    intro X11 C11 π11 m11 v11 h11
    refine exObj s ?_
    intro X12 C12 π12 m12 v12 h12
    refine exObj s ?_
    intro X13 C13 π13 m13 v13 h13
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))))).ground B)).pair ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))).ground B)).pair (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))).ground B)))))))
      (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))))))).ground B)).eq ((h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))).ground B)).pair ((h6.comp ((m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))).ground B)).pair ((h7.comp ((m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))).ground B)).pair (h8.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)))))))
      (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))))))).ground B)).eq ((h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)).pair ((h10.comp ((m11.trans (m12.trans m13)).ground B)).pair ((h11.comp ((m12.trans m13).ground B)).pair (h12.comp (m13.ground B)))))))
      (Defined.and (frame_low s (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))).ground B)))
      (Defined.and (frame_low s (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))).ground B)) (h6.comp ((m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))).ground B)) (h7.comp ((m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))).ground B)) (h8.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)))
      (Defined.and (frame_low s (h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)) (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h11.comp ((m12.trans m13).ground B)) (h12.comp (m13.ground B)))
      (Defined.and (le_def s (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))))).ground B)) (h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)))
      (Defined.and (keep_low s (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))))).ground B)) (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h11.comp ((m12.trans m13).ground B)) (h12.comp (m13.ground B)))
      (separate_test_low s h13 (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))))).ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))).ground B)) (h6.comp ((m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13)))))).ground B)) (h7.comp ((m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))).ground B)) (h8.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)) (h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)) (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h11.comp ((m12.trans m13).ground B)) (h12.comp (m13.ground B))))))))))))


theorem sum_low (x : Obj A) : WRel (SumOf x) := by
  intro X Γ y z h k
  exact (sum_test_low s (.const _ x) h k).congr
    (by intro i; simp only [SumOf,keep_iff,separate_iff])

#print axioms sum_low

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
