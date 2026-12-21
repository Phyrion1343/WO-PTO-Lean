import OneYTruth.WeakTR.PortLiteralLeast

/-! The outer natural-number sum. At its least bad index a nontrivial run of threes returns to the preceding summand. -/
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

theorem threes_wide (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (M : ℕ) :
    Wide (fun x => ∃ k, num A k = x ∧ AtThrees ht₀ A M k) := by
  intro X Γ x h
  refine Defined.exN ?_
  intro Y Δ π u i d
  refine (Defined.arithmetic s ((Expr.num A d).eq (h.comp (u.ground B)))).and
    (Defined.exN ?_)
  intro Z Θ ρ v j g
  exact (stranded_def s M g).and ((Defined.test _ g (v.num d)).and
    ((widthNo ht₀ M).defines g (v.num d)))

theorem no_threes {k : N} (book : Ledger ht₀ M t K) (r : AtThrees ht₀ A M k) : False := by
  obtain ⟨_,_,⟨a,rfl,i,b,c,e⟩,least⟩ := Wide.minimal s
    (P:=fun x => ∃ k, num A k = x ∧ AtThrees ht₀ A M k)
    (threes_wide s ht₀ A M) ⟨_,numeral_ord A k,_,rfl,r⟩
  subst a
  rcases pure_cases ht₀ A M _ c with ⟨l,h⟩|⟨j,w,l,p,u⟩
  · exact b.not_one s l h
  apply least (num A j) (by rw [w];exact (SetTree.successor _ _ _).mpr (.inr rfl))
  refine ⟨_,rfl,?_⟩
  obtain ⟨q,d,_,f⟩ := b.descend s p (.inl u)
  rw [w] at c
  obtain ⟨o,v|⟨z,y⟩⟩ := pure_step ht₀ A M _ _ _ c w l d
  · exact ⟨q,f,o,v⟩
  obtain ⟨_,_,a',r'⟩ := new_cost s book c w l d y
  exact reduce_lower s book f o z r' a'
#print axioms no_threes


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
