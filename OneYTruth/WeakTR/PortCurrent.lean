import OneYTruth.WeakTR.PortDisplayCode

/-! States along the fixed counterexample, paired with their displays. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


def Current (op cost : Class₂ A) (n : ℕ) (b bound Θ₀ cap scene w x y : Obj A) :=
  mem x scene ∧ SimpleRecord b x ∧ ∃ d p f l e q h t homes reds tickets r,
    x = Diagram d p f l ∧ y = Diagram e q h t ∧ lookup f (zero A) w ∧ mem (zero A) reds ∧
    DisplayCode op cost n b bound Θ₀ cap r d p f l homes reds tickets e q h t

theorem current_def (po : WRel op) (pc : WRel cost) (n : ℕ) (b bound Θ₀ cap scene w : Obj A) (x₀ : Shown B Γ p) (y₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Current op cost n b bound Θ₀ cap scene w (p τ) (q τ)) := by
  exact (Defined.and (Defined.arithmetic s (x₀.mem (Expr.const _ scene)))
    (Defined.and (simpleRecord_low s b x₀)
    (by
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
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))))))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))))))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))))))).ground B)).pair ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))))).ground B)).pair (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))))).ground B)))))))
        (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))))))))).ground B)).eq ((h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))).ground B)).pair ((h6.comp ((m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))).ground B)).pair ((h7.comp ((m8.trans (m9.trans (m10.trans (m11.trans m12)))).ground B)).pair (h8.comp ((m9.trans (m10.trans (m11.trans m12))).ground B)))))))
        (Defined.and (Defined.arithmetic s ((h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))))).ground B)).entry (Expr.const _ (zero A)) (Expr.const _ w)))
        (Defined.and (Defined.arithmetic s ((Expr.const _ (zero A)).mem (h10.comp ((m11.trans m12).ground B))))
        (displayCode_low s po pc n b bound Θ₀ cap h12 (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))))))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))))))).ground B)) (h3.comp ((m4.trans (m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))))).ground B)) (h4.comp ((m5.trans (m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))))).ground B)) (h9.comp ((m10.trans (m11.trans m12)).ground B)) (h10.comp ((m11.trans m12).ground B)) (h11.comp (m12.ground B)) (h5.comp ((m6.trans (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12)))))).ground B)) (h6.comp ((m7.trans (m8.trans (m9.trans (m10.trans (m11.trans m12))))).ground B)) (h7.comp ((m8.trans (m9.trans (m10.trans (m11.trans m12)))).ground B)) (h8.comp ((m9.trans (m10.trans (m11.trans m12))).ground B))))))))))


variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

theorem Display.current (sv : SimpleRecord b (Diagram d p₀ f l₀)) (look : lookup f (zero A) w)
    (mem₀ : mem (Diagram d p₀ f l₀) scene) (first : mem (zero A) reds) :
    Current op cost k₀ b bound Θ₀ cap scene w (Diagram d p₀ f l₀) (Diagram e p₁ f' l₁) := by
  obtain ⟨_,c⟩ := dv.code s rs pos
  exact ⟨mem₀,sv,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,look,first,c⟩

#print axioms current_def
#print axioms Display.current

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
