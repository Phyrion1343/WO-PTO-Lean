import OneYTruth.WeakTR.PortRightAnchor

/-! A last segment attached to the base must be exhausted before another visible move. -/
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

def Live (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (i : N) (K : Class₂ A) (z : Obj A) :=
  ∃ j, Bad (Work ht₀ A M) (num A j) ∧ Anchored ht₀ A M i j ∧ ResultBoard ht₀ M j K z

theorem clear_base (book : Ledger ht₀ M t K) (w : width ht₀ A M ι₂ = slot A 7)
    (l : Le (slot A 7) a) (b : Bad (Work ht₀ A M) (num A ι₀)) (q : Anchored ht₀ A M ι₂ ι₀)
    (v : WithBase ht₀ M ι₀ K z a m) : Live ht₀ M ι₂ K z := by
  let E := Work ht₀ A M
  let P (x : Obj A) := ∃ j, Bad E (num A j) ∧ Anchored ht₀ A M ι₂ j ∧
    Mounted ht₀ M j K z a ∧ Receipt ht₀ M j K (slot A 3) a (width ht₀ A M j) x
  have e : WRel E := work_low s ht₀ A M
  have d : Wide P := by
    intro X Γ x x₀
    refine Defined.exN ?_
    intro Y Δ π h j u
    have y := plain s u
    refine (Bad.wide s (J:=E) e (Expr.num A u)).and ((anchored_def s ht₀ M A ι₂ y).and
      ((mounted_def s ht₀ M y book.wide (.const _ _) (.const _ _)).and ?_))
    refine (y.apply (widthNo ht₀ M)).use (P:=fun v k =>
      Receipt ht₀ M (j v) K (slot A 3) a (num A k) (x (π v))) ?_
    intro Z Θ ρ k f h'
    exact receipt_def s ht₀ _ book.wide (y.comp f) (.const _ _) (.const _ _)
      (Expr.num A h') (x₀.comp ((h.trans f).ground B))
  have init : P m ∧ IsOrd m := by
    obtain ⟨_,_,_,_,_,_,low,tab,rfl,h,r⟩ := v
    exact ⟨⟨_,b,q,h.mount s low tab,r⟩,r.cost.1⟩
  obtain ⟨_,_,⟨j,b₀,q₀,f,r⟩,min₀⟩ := Wide.minimal s (P:=P) d ⟨_,init.2,init.1⟩
  obtain ⟨i,st⟩ := cheapest s b₀
  have lt := l.up (numeral_ord _ _) r.within
  obtain ⟨u,tip⟩ := precedes (full _ _) ((numeral_ord _ _).1 _ lt _ ((slot_lt _ 0 7).mpr (by decide)))
  have fr := frozen_size ht₀ st.1.1 tip
  have g := f.keep fr (tip.2 _ r.within)
  have k := q₀.keep w fr lt
  obtain ⟨_,p,⟨_,eq⟩|r'⟩ := r.base_step s book st q₀.1 tip
  · rw [eq] at g
    exact ⟨_,st.2.1,k,(result_iff s).mpr g⟩
  exact (min₀ _ p ⟨_,st.2.1,k,g,r'⟩).elim

#print axioms clear_base
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
