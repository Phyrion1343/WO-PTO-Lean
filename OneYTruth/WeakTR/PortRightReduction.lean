import OneYTruth.WeakTR.PortRightSeven

/-! Section 7.2. The only remaining obstruction to descent on the actual work tree is the seven-column prefix. -/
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

omit [Nonempty N] [Nonempty R] in
theorem empty_rel (A : Numbers B) : WRel (fun _ _ : Obj A => False) := by
  intro X Γ x y v _
  exact (Defined.arithmetic s (v.eq v)).neg.congr (fun _ => ⟨fun h => h rfl,False.elim⟩)

theorem initial_play (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (K : Class₂ A) :
    ∃ z, ResultBoard ht₀ M A.raw.zero K z ∧ ¬Bad RightMove z := by
  obtain ⟨p,f,l,h,q,r⟩ := start_game s ht₀ A M
  refine ⟨_,⟨AtStart A M,fun _ _ => False,_,_,_,_,atStart_low s A M,empty_rel s A,rfl,h,
    ⟨?_,?_,?_,?_⟩⟩,r⟩
  · intro _ _ _ t
    exact t.elim
  · intro _ _ t
    exact t.elim
  · intro i x m v a ne
    exact (ne (MarkAt.unique h.frm.data.single a (q i (h.ends v).1))).elim
  · intro y lo hi
    exact .inl ((start_full ht₀ A M y).mpr ⟨lo,hi⟩)

theorem reduce_to_seven (ht₀ : ModelOf numberTruth B.test B.sets) (M : ℕ) (A : Numbers B)
    (bad : Bad (Work ht₀ A M) (num A A.raw.zero)) :
    ∃ i, width ht₀ A M i = slot A 7 ∧ Anchored ht₀ A M i A.raw.zero ∧
      Bad (Work ht₀ A M) (num A i) := by
  obtain ⟨i,w,p⟩ := first_anchor ht₀ A M
  refine ⟨i,w,p,?_⟩
  by_contra safe
  obtain ⟨t,K,book⟩ := work_ranks s ht₀ A M
  obtain ⟨z,b,q⟩ := initial_play s ht₀ M K
  exact q (bad_of_persists s (S:=Live ht₀ M i K) (right_low s A)
    (live_wide s book i) (live_turn s book w safe) ⟨_,bad,p,b⟩)

#print axioms reduce_to_seven
end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
