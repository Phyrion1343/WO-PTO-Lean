import OneYTruth.WeakTR.PortRightBlockTwin

/-! Transfer a bad continuation back to a matching single genuine work history. -/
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

theorem twin_bad (M : ℕ) (p : MatchTail A M ι₀ ι₁ (digit A 3) A.raw.zero)
    (bad : Bad (Work ht₀ A M) (num A ι₁)) :
    Bad (Work ht₀ A M) (num A ι₀) := by
  let E := Work ht₀ A M
  let P (x : Obj A) := ∃ i j, num A i = x ∧ MatchTail A M i j (digit A 3) A.raw.zero ∧ Bad E (num A j)
  have e : WRel E := work_low s ht₀ A M
  have d : Wide P := by
    intro X Γ x x₀
    refine Defined.exN ?_
    intro Y Δ π h i u
    refine Defined.exN ?_
    intro Z Θ ρ k j v
    exact (Defined.arithmetic s ((Expr.num A (k.num u)).eq (x₀.comp ((h.trans k).ground B)))).and
      ((((plain s (k.num u)).pair A (plain s v)).test
        ((plain s (Term.const _)).pair A (plain s (Term.const _))) (tailTestIndex M)).and
      (Bad.wide s (J:=E) e (Expr.num A v)))
  refine bad_of_persists s (S:=P) e d ?_ ⟨_,_,rfl,p,bad⟩
  rintro _ ⟨i,j,rfl,t,q⟩
  obtain ⟨_,⟨_,_,g,rfl,w⟩,b⟩ := (Bad.iff_step s (J:=E) e).mp q
  obtain rfl := SetTree.injective A g
  obtain ⟨v,u,k⟩ := twin_zero ht₀ A _ _ _ _ t w
  exact ⟨_,(work_eq ht₀ A M _ _).mpr u,_,_,rfl,k,b⟩

theorem clear_blocks (M : ℕ) (book : Ledger ht₀ M t K)
    (bad : Bad (Work ht₀ A M) (num A ι₁))
    (p : FitsPanel A M ι₀ ι₁ (digit A 3) A.raw.zero)
    (v : Receipt ht₀ M ι₁ K (zero A) (width ht₀ A M ι₀) (width ht₀ A M ι₁) m) :
    Bad (Work ht₀ A M) (num A ι₀) := by
  let E := Work ht₀ A M
  let P (x : Obj A) := ∃ j, Bad E (num A j) ∧ FitsPanel A M ι₀ j (digit A 3) A.raw.zero ∧
    Receipt ht₀ M j K (zero A) (width ht₀ A M ι₀) (width ht₀ A M j) x
  have e : WRel E := work_low s ht₀ A M
  have d : Wide P := by
    intro X Γ x x₀
    refine Defined.exN ?_
    intro Y Δ π h j u
    have y := plain s u
    refine (Bad.wide s (J:=E) e (Expr.num A u)).and (Defined.and ?_ ?_)
    · exact ((plain s (Term.const _)).pair A y).test
        ((plain s (Term.const _)).pair A (plain s (Term.const _))) (panelIndex M)
    refine (y.apply (widthNo ht₀ M)).use (P:=fun w k =>
      Receipt ht₀ M (j w) K (zero A) (width ht₀ A M ι₀) (num A k) (x (π w))) ?_
    intro Z Θ ρ k f a
    exact receipt_def s ht₀ _ book.wide (y.comp f) (.const _ _) (.const _ _)
      (Expr.num A a) (x₀.comp ((h.trans f).ground B))
  obtain ⟨_,_,⟨j,b,h,v⟩,min₀⟩ := Wide.minimal s (P:=P) d ⟨_,v.cost.1,_,bad,p,v⟩
  obtain ⟨_,⟨_,q,g,rfl,w⟩,b'⟩ := (Bad.iff_step s (J:=E) e).mp b
  obtain rfl := SetTree.injective A g
  have panel := frozen_panel ht₀ A _ _ _ _ h ((SetTree.lt_num _ _ _).mp v.within) w.1
  obtain ⟨_,l,⟨_,eq⟩|r⟩ := v.block_step s book w
  · exact twin_bad s ht₀ _ (panel_tail ht₀ A _ _ _ _ _ panel
      ((add_start ht₀ A _).trans (SetTree.injective A eq))) b'
  exact (min₀ _ l ⟨_,b',panel,r⟩).elim

#print axioms clear_blocks

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
