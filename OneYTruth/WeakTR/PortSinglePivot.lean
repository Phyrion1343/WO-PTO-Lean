import OneYTruth.WeakTR.PortSingleSlide

/-! At a top payment the physical heating pivot is exactly the predecessor of the auxiliary pivot. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.pivot :
    ∃ a, Register.Later a r ∧ Rising ht₀ M ι₀ ι₁ a x' u' c := by
  obtain ⟨o,_,sz,l⟩ := hot.fire.2.2.1
  obtain ⟨_,v,⟨_,rfl⟩|⟨k,_⟩⟩ := jt.src.tip jt.cut sz
  · exact ⟨_,l,jt.mv,v,(by
      obtain ⟨_,sz₀,pos⟩ := (hot.src.points _ (jt.src.ends jt.cut).1).positive
      rwa [sz.unique hot.src.words sz₀])⟩
  exact (hot.fire.root.1.off_chip hot.src.data.single k rfl).elim

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.height_fin : mem r (omega A) := by
  obtain ⟨_,l,heat⟩ := jt.pivot hot
  obtain ⟨_,p,v⟩ := Register.next_index heat.fin
  obtain rfl := later_same p l (member_ord (omega_ord _) v) hot.ord
  exact v

variable (ls : Register.Later s₀ r) (heat : Rising ht₀ M ι₀ ι₁ s₀ x' u' c)
include ls heat
theorem JointStep.warm_iff (p : D i j) (ne : i ≠ x) :
    Warm f l₀ r x i ↔ OnPath M ι₀ s₀ x' j := by
  rw [← jt.src.path_iff s jt.low jt.cut p (.lift heat.pos ls) hot.ord heat.fin]
  refine ⟨fun t => t.elim (fun u => u.1.2) And.right,fun t => ?_⟩
  have m := (jt.src.ends p).1
  rcases hot.src.points _ m with ⟨k,_⟩|⟨k,_⟩|⟨_,_,k,_⟩|exit₀
  · exact .inl ⟨⟨.inl k,t⟩,ne⟩
  · exact .inl ⟨⟨.inr k,t⟩,ne⟩
  · exact .inr ⟨k.chip,t⟩
  obtain ⟨_,e,_⟩ := (t.first s (hot.src.inside r) m (link_low s _ _)).resolve_left ne
  exact (opposite (numeral_ord _ _) (HasPlace.link e hot.src.words exit₀.2.2.2.1).2
    (jt.src.owner_height hot.fire.2.2.1)).elim

omit ls in
theorem JointStep.hot_bottom (p : Twin D g g' i v) :
    Leg M ι₁ (zero A) v w ↔ ChildOf (Twin D g g') p₂ i w := by
  refine jt.bottom s hot.ed (hot.src.path _ _ _ (hot.fire.payment hot.src)) ?_ ?_ p
  · intro k i v y w t q l n u a
    by_cases off : OnPath M ι₀ s₀ x' i
    · rcases u with z|ne
      · exact heat.side t q l n (.inl z) a
      exact heat.parent s t q l n ne off (.inl (.inl ⟨heat.pos,rfl⟩)) (full _ _) a
    exact heat.side t q l n (.inr off) a
  intro k j v y w t q l n a
  exact heat.seam s t q l n (.inl (.inl ⟨heat.pos,rfl⟩)) (full _ _) a

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
