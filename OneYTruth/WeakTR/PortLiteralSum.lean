import OneYTruth.WeakTR.PortLiteralHold

/-! The upper work order followed by the 134 case and the lower natural sum. Minimal bad labels implement the paper's descending block sums. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual

open Local.Diagram.Static.Rows
variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem no_bare (book : Ledger ht₀ M t K)
    (b : Stranded ht₀ A M ι₀) (h : B.test (highIndex M) ι₀ A.raw.zero)
    (w : (widthNo ht₀ M).app ι₀ = digit A 3) : False := by
  obtain ⟨p,u⟩ := bare_action ht₀ A _ _ h w
  obtain ⟨q,d,_,f⟩ := b.descend s p (.inl u)
  exact no_threes s (k:=(widthNo ht₀ M).app q) book ⟨q,f,bare_step ht₀ A M _ _ h w d,rfl⟩

theorem no_upper (book : Ledger ht₀ M t K)
    (b : Stranded ht₀ A M A.raw.zero) : False := by
  let P (x : Obj A) := ∃ i, Stranded ht₀ A M i ∧ B.test (highIndex M) i A.raw.zero ∧
    B.test lessIndex (digit A 3) ((widthNo ht₀ M).app i) ∧ K (num A i) x
  have e : Wide P := by
    intro X Γ x h
    refine Defined.exN ?_
    intro Y Δ π u i g
    have a := plain s g
    have k : Known B Δ (fun _ => digit A 3) := plain s (Term.const _)
    exact (stranded_def s M g).and ((Defined.test _ g (Term.const _)).and
      ((k.test (a.apply (widthNo ht₀ M)) lessIndex).and
        (book.wide (Expr.num A g) (h.comp (u.ground B)))))
  obtain ⟨x,r⟩ := book.assigns _ (full A _) (Base.work_good s ht₀ M A)
  obtain ⟨h,l⟩ := upper_origin ht₀ A M
  obtain ⟨_,_,⟨i,f,g,t,v⟩,least⟩ := Wide.minimal s (P:=P) e ⟨x,cost_ordinal book r,_,b,h,l,r⟩
  obtain ⟨p,u⟩ := high_gate ht₀ A M _ g t
  obtain ⟨q,d,a,z⟩ := f.descend s p u
  obtain ⟨k,w|⟨w,y⟩⟩ := high_stays ht₀ A M _ _ g t d a
  · exact no_bare s book z k w
  obtain ⟨_,r',l'⟩ := follow_work s book v (raw_work ht₀ A _ _ _ ⟨d,y,a⟩)
  exact least _ l' ⟨_,z,k,w,r'⟩

#print axioms no_upper


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
