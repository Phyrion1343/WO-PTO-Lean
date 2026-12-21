import OneYTruth.WeakTR.PortSinglePivot

/-! Unaffected columns stay aligned. In the hot cone the new word length is the physical height. -/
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
section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

variable (ls : Register.Later s₀ r) (heat : Rising ht₀ M ι₀ ι₁ s₀ x' u' c)
include ls heat
theorem JointStep.side_rows (p : Image h k i v) (q : Image g' k j w)
    (off : k = zero A ∨ ¬OnPath M ι₀ s₀ x' j)
    (tr : ∀ z w, lookup f i z → lookup W₀ v w → Transport Eq (Image h k) z w)
    (d₀ : D i j) : ReadColumn ht₀ M ι₁ (Twin D g g') W₀ l₂ v w := by
  have l := (jt.lg.coordinates q).1
  have n := (jt.lg.coordinates q).2.1
  have t := jt.actual s q
  obtain ⟨z',a⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  obtain ⟨z,m,top₀,b₀,c₀,st,tag,rows⟩ := jt.src.rows d₀
  have tr₀ := tr _ _ b₀ a
  have z₀ := moved_word s c₀ (image_low s _ _) (hot.map.single _) (hot.all p b₀) tr₀
  have st₁ : Stats ht₀ A M ι₁ w m top₀ := by
    have h := heat.values s t l n st
    by_cases d : OnPath M ι₀ s₀ x' j
    · obtain rfl := off.resolve_right (fun y => y d)
      have fin : mem m (omega A) := by obtain ⟨_,_,rfl,_⟩ := st;exact full _ _
      exact h.1 d _ (sum_zero s (member_ord (omega_ord _) fin))
    exact h.2 d
  refine ⟨_,_,_,a,z₀,st₁,tag.same (fun _ => kind_image s hot.map hot.lab p),?_⟩
  intro m y pos
  by_cases u₀ : ∃ i, y = Addr i
  · obtain ⟨i₁,rfl⟩ := u₀
    obtain ⟨_,d₁,e₁⟩ := (Copied.mirror ⟨_,_,b₀,a,tr₀⟩ hot.src.words hot.tab.words _ _).mp
      ⟨_,a,pos⟩
    obtain ⟨_,_,q₁,hq,q₂⟩ := jt.src.at_real d₀ d₁
    obtain ⟨_,q₃,q₄⟩ := jt.new_leg s q₁ e₁ l ((jt.sm.eq _ _ _).mp e₁).2.1
    exact .inr ⟨_,_,_,rfl,q₃,hq,heat.side t q₄ l n off q₂⟩
  obtain ⟨_,_,g₀⟩ := pos
  obtain ⟨_,_,_,d,rfl,rfl,⟨_,_,_,e,_⟩|⟨_,rfl⟩⟩ := tr₀.spec.mp g₀.1
  · exact (u₀ ⟨_,e⟩).elim
  rcases rows _ _ ⟨_,_,d,g₀.2⟩ with ⟨e₀,e₁,e₂,h₁⟩|⟨_,_,_,e,_⟩
  · refine .inl ⟨e₀,e₁,e₂,?_⟩
    subst j
    rcases (jt.lg.coordinates q).2.2 with rfl|eq
    · exact jt.lg.pos.domain.single q (jt.lg.initial s n)
    have ex := eq.same (jt.src.ends jt.cut).2.1 (numeral_ord _ _)
    subst x'
    have path := (jt.src.path_iff s jt.low jt.cut jt.cut (.lift heat.pos ls) hot.ord heat.fin).mp
      (.refl _ _)
    obtain rfl := off.resolve_right (fun y => y path)
    exact jt.lg.pos.domain.single q (jt.lg.initial s n)
  exact (u₀ ⟨_,e⟩).elim
end

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

variable (ls : Register.Later s₀ r) (heat : Rising ht₀ M ι₀ ι₁ s₀ x' u' c)
include ls heat
theorem JointStep.warm_size (p : Image h k i v) (q : Image g' k j w)
    (warm : Warm f l₀ r x i) (d₀ : D i j)
    (sz : SizeAt f i a) (sz' : SizeAt W₀ v a') (st : Stats ht₀ A M ι₀ j a z) :
    Stats ht₀ A M ι₁ w a' z ∧ mem a' (omega A) := by
  have ne : i ≠ x := warm.elim (fun h => h.2) (fun h =>
    hot.fire.root.1.off_chip hot.src.data.single h.1)
  have t := (jt.warm_iff s hot ls heat d₀ ne).mp warm
  have m₀ : mem a (omega A) := by obtain ⟨_,_,rfl,_⟩ := st; exact full _ _
  have h₀ : Le r a := (Warm.height s hot.src hot.fire (hot.member p) warm sz).2
  obtain ⟨le,n,_⟩ := jt.lg.coordinates q
  obtain ⟨_,a₀,b₀,c₀⟩ := finite_shift s ht₀ m₀ (le.up (omega_ord _) jt.lg.copies)
    (jt.height_fin hot) h₀
  obtain rfl := ShiftRow.single s (hot.count p) b₀ (hot.heated s p warm sz sz')
  exact ⟨(heat.values s (jt.actual s q) le n st).1 t _ a₀,c₀⟩
end


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
