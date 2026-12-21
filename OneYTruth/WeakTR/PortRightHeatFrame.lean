import OneYTruth.WeakTR.PortRightMeets

/-! The actual height bound at a parent gives the missing capacity inequality for the new forest. -/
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

omit s [Nonempty R] [Nonempty O] in
theorem leg_capacity (p : Leg M ι₀ r i j) (v : mem i (width ht₀ A M ι₀))
    (st : Stats ht₀ A M ι₀ j a b) : Le r a := by
  obtain ⟨_,_,_,rfl,rfl,rfl,p⟩ := p
  obtain ⟨_,e,rfl,_⟩ := st
  obtain rfl := SetTree.injective A e
  exact (le_num _ _ _).mpr
    (Script.Internal.bounds ht₀ A _ _ _ _ _ ((SetTree.lt_num _ _ _).mp v) p).2.2.1

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem hot_bound (p : Link W₀ j v w) :
    (mem v e ∧ mem w v) ∧ ∃ a, HeightAt W₀ w a ∧ Le j a := by
  have n := hot.tab.full.domain p.choose_spec.1
  obtain ⟨_,u₀⟩ := Twin.all jt.sm jt.lg jt.win _ n
  obtain ⟨_,_,_,_,c,_,_,s₀,_,z⟩ := jt.hot_rows s hot u₀
  rcases z _ _ ((Link.address hot.tab.words c).mp p) with ⟨eq,_⟩|⟨_,_,eq,q,f⟩
  · exact (tag₀₂ A (pair_split eq).1).elim
  obtain rfl := (pair_split eq).2
  obtain ⟨_,_,_,_,q₀,a₀,l₀,t₀,_,_⟩ := jt.hot_rows s hot q
  have t := (jt.ends s u₀).2.2
  refine ⟨⟨n,(Twin.lt jt.sm jt.lg jt.win q u₀).mpr (f.bounds ht₀ t s₀).1⟩,
    _,⟨?_,_,⟨_,q₀,a₀⟩,l₀⟩,leg_capacity ht₀ f t t₀⟩
  obtain ⟨_,_,rfl,_⟩ := t₀
  exact numeral_ord _ _

theorem JointStep.heat_frame : Frame e p₂ W₀ l₂ :=
  ⟨hot.tab.size,hot.tab.edges,hot.tab.tree,hot.tab.full,hot.tab.data,hot.tab.words,
    fun _ _ _ p => (hot_bound s jt hot p).1,
    fun _ _ _ p => (hot_meets s jt hot p).2.1,
    fun _ _ _ p => (hot_meets s jt hot p).1,by
      intro i y j p
      obtain ⟨_,h,l⟩ := (hot_bound s jt hot p).2
      exact ⟨_,.inl ⟨(hot_meets s jt hot p).2.2,h⟩,l⟩,fun _ n => hot_point s jt hot n⟩

theorem JointStep.heat_match : Matches ht₀ M ι₁ (Twin D g g') e p₂ W₀ l₂ :=
  ⟨jt.heat_frame s hot,Twin.single jt.sm jt.lg jt.win,fun p => jt.ends s p,
    Twin.all jt.sm jt.lg jt.win,fun p q => Twin.lt jt.sm jt.lg jt.win p q,
    fun p => jt.hot_bottom s hot p,fun p => jt.hot_rows s hot p⟩
#print axioms JointStep.heat_match

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
