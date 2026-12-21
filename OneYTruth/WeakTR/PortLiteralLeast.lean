import OneYTruth.WeakTR.PortLiteralPrefixPay

/-! Minimize the work rank within a fixed lower summand. An obstruction at that summand must already occur at its first point. -/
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

def AtThrees (ht₀ : ModelOf numberTruth B.test B.sets) (A : Numbers B) (M : ℕ) (k : N) :=
  ∃ i, Stranded ht₀ A M i ∧ B.test (cleanIndex M) i k ∧ (widthNo ht₀ M).app i = k

def AlongLower (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (K : Class₂ A) (k : N) (x : Obj A) :=
  ∃ i v, Stranded ht₀ A M i ∧ B.test (cleanIndex M) i k ∧
    B.test lessIndex k ((widthNo ht₀ M).app i) ∧ Synced A M i v k ∧ K (num A v) x

theorem along_lower (book : Ledger ht₀ M t K) (k : N) : Wide (AlongLower ht₀ M K k) := by
  intro X Γ x h
  refine Defined.exN ?_
  intro Y Δ π u i d
  refine Defined.exN ?_
  intro Z Θ ρ v j g
  have r := plain s (v.num d)
  have k₀ : Known B Θ (fun _ => k) := plain s (Term.const _)
  exact (stranded_def s M (v.num d)).and ((r.test k₀ (cleanIndex M)).and
    ((k₀.test (r.apply (widthNo ht₀ M)) lessIndex).and
    (((r.pair A (plain s g)).test k₀ (syncIndex M)).and
      (book.wide (Expr.num A g) (h.comp ((u.trans v).ground B))))))

theorem reduce_lower {k : N} (book : Ledger ht₀ M t K)
    (st : Stranded ht₀ A M ι₀) (cl : B.test (cleanIndex M) ι₀ k)
    (l : B.test lessIndex k ((widthNo ht₀ M).app ι₀))
    (y : Synced A M ι₀ ι₁ k) (r : K (num A ι₁) x) :
    AtThrees ht₀ A M k := by
  obtain ⟨_,_,⟨i,v,b,a,h,z,t⟩,least⟩ := Wide.minimal s (P:=AlongLower ht₀ M K k)
    (along_lower s book k) ⟨_,cost_ordinal book r,_,_,st,cl,l,y,r⟩
  obtain ⟨p,u⟩ := clean_gate ht₀ A M _ _ a h
  obtain ⟨q,d,c,e⟩ := b.descend s p u
  obtain ⟨a',eq|⟨w,j,f,g⟩⟩ := same_level ht₀ A M _ _ _ _ a h z d c
  · exact ⟨_,e,a',eq⟩
  obtain ⟨_,r',l'⟩ := follow_work s book t (raw_work ht₀ A _ _ _ f)
  exact (least _ l' ⟨_,_,e,a',w,g,r'⟩).elim
#print axioms reduce_lower


end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
