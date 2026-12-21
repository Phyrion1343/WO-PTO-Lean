import OneYTruth.WeakTR.PortRightLastBlock

/-! The added copies have a real receipt from the previous parameter. Any unrestricted motion inside them strictly spends this receipt. -/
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

variable {ht₀ : ModelOf numberTruth B.test B.sets}
theorem Cheapest.blocks (step : Cheapest ht₀ A M ι₀ ι₁)
    (book : Ledger ht₀ M t K) (pos : mem (zero A) (count ht₀ A M ι₁))
    (tip : Register.Later u (width ht₀ A M ι₀))
    (pay : Payment M ι₀ (zero A) (zero A) (slot A 3))
    (b : Stats ht₀ A M ι₀ (slot A 3) (tag₁ A) (tag₁ A))
    (q : Leg M ι₀ (zero A) (slot A 3) (zero A))
    (st : B.test (stepIndex M) ι₀ ι₂) (z : (countNo ht₀ M).app ι₂ = A.raw.zero) :
    width ht₀ A M ι₂ = u ∧ FitsPanel A M ι₂ ι₁ (digit A 3) A.raw.zero ∧
    ∃ m, Receipt ht₀ M ι₁ K (zero A) u (width ht₀ A M ι₁) m := by
  obtain ⟨p,k,w,o,f,v⟩ := step.issue book pos tip pay
  obtain ⟨m,y⟩ := price_receipt s book v
  obtain ⟨_,rfl⟩ := (numbers _ _).mp ((omega_ord A).1 _ (full _ _) _ tip.1)
  obtain ⟨_,_,_,a,d,e,r⟩ := pay
  obtain rfl := SetTree.injective A a
  obtain rfl := SetTree.injective A d
  obtain rfl := SetTree.injective A e
  obtain ⟨_,a,h,l⟩ := b
  obtain rfl := SetTree.injective A a
  obtain ⟨t',b',w',j'⟩ := extra_blocks ht₀ A _ _ _ _ _ step.1.1 st z (succ_eq tip) r
    (SetTree.injective A h) (SetTree.injective A l) ((leg_num _ _ _ _ _ _).mp q)
    ((SetTree.lt_num _ _ _).mp pos)
  obtain ⟨t₀,w₀⟩ := tail_panel ht₀ A _ _ _ _ _ f
  exact ⟨congrArg (num A) w',j',m,p,k,_,_,rfl,o,congrArg (num A) w₀,
    by rw [w₀,SetTree.injective A o];exact t',t₀,(SetTree.lt_num _ _ _).mpr b',v,y⟩

theorem Receipt.block_step (v : Receipt ht₀ M ι₀ K (zero A) a (width ht₀ A M ι₀) m)
    (book : Ledger ht₀ M t K) (st : WorkStep ht₀ A M ι₀ ι₁) :
    ∃ m', mem m' m ∧ StringAt ht₀ M ι₁ K (zero A) a (width ht₀ A M ι₁) m' := by
  obtain ⟨_,tip⟩ := precedes (full _ _) ((numeral_ord _ _).1 _ v.within _ v.bounds.1)
  rcases v.active s book st.1 tip with q|⟨mv,w,l,n⟩
  · exact q
  have z : count ht₀ A M ι₁ = zero A := by
    rcases st.2.2 with z|z
    · exact congrArg (num A) z
    obtain ⟨_,_,_,r,t',g,p⟩ := mv.paid
    obtain rfl := SetTree.injective A r
    obtain rfl := SetTree.injective A t'
    obtain rfl := SetTree.injective A g
    exact (no_work_at_zero ht₀ A _ _ p z).elim
  rw [mv.extent.2.2 z]
  exact ⟨_,l,n.imp_right (fun b => b.hold mv.extent.2.1 (.inr rfl))⟩
#print axioms Receipt.block_step

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
