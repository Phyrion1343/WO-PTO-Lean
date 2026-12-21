import OneYTruth.WeakTR.PortSingleSide

/-! Every positive link of a heated non-root column projects to its true parent after the rise. -/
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

variable (ls : Register.Later s₀ r) (heat : Rising ht₀ M ι₀ ι₁ s₀ x' u' c)
include ls heat
theorem JointStep.warm_rows (p : Image h k i v) (q : Image g' k j w)
    (warm : Warm f l₀ r x i) (d₀ : D i j) :
    ReadColumn ht₀ M ι₁ (Twin D g g') W₀ l₂ v w := by
  obtain ⟨a,word₀,z,sz⟩ := hot.new_size s p
  obtain ⟨q₀,n,u₀,z₀,c₀,u₁,tag,v₀⟩ := jt.src.rows d₀
  have sz₀ : SizeAt f i n := ⟨_,z₀,c₀⟩
  have sz₁ : SizeAt W₀ v a := ⟨_,z,sz⟩
  obtain ⟨stats,fin⟩ := jt.warm_size s hot ls heat p q warm d₀ sz₀ sz₁ u₁
  refine ⟨_,_,_,z,sz,stats,tag.same (fun _ => kind_image s hot.map hot.lab p),?_⟩
  intro j₀ y s₀
  have pl := HasPlace.span ⟨_,_,z,s₀⟩ hot.tab.words sz₁
  have jf := Le.up pl.2 (omega_ord _) fin
  obtain ⟨i₀,r₀⟩ := Slide.total s hot.ord (hot.count p) hot.positive (member_ord (omega_ord _) jf)
  have pos := (r₀.in_port s (hot.count p) hot.positive (hot.heated s p warm sz₀ sz₁)).mp pl
  obtain ⟨_,p₀'⟩ := c₀.find pos
  have big := Le.down (Warm.height s hot.src hot.fire (hot.member p) warm sz₀).2 c₀.finish
    (jt.src.owner_height hot.fire.2.2.1)
  rcases v₀ _ _ p₀' with ⟨_,e,_⟩|⟨i₁,j₁,_,rfl,u₂,lv,e⟩
  · exact (SetTree.irrefl _ (e ▸ big)).elim
  have l' := (jt.lg.coordinates q).1
  have n₀ := (jt.lg.coordinates q).2.1
  have z' : Link f i₀ i i₁ := ⟨_,z₀,p₀'⟩
  obtain ⟨_,a₀⟩ := jt.sm.full l' (jt.sm.ord.1 _ ((jt.sm.eq _ _ _).mp p).2.1 _
    (hot.src.prior _ _ _ z').2)
  have r₁ := (hot.raise_link s p warm r₀).mpr ⟨_,z',a₀⟩
  obtain rfl := sz.unique s₀ ((Link.address hot.tab.words z).mp r₁)
  obtain ⟨_,b₀,g₀⟩ := jt.new_leg s u₂ a₀ l' ((jt.sm.eq _ _ _).mp a₀).2.1
  have ne : i ≠ x := warm.elim (fun h => h.2) (fun h =>
    hot.fire.root.1.off_chip hot.src.data.single h.1)
  have old : mem n (omega A) := by obtain ⟨_,_,rfl,_⟩ := u₁;exact full _ _
  obtain ⟨_,lv',r₁',nf⟩ := lv.slide s ht₀ ls heat.pos (jt.height_fin hot)
    (Le.up pos.2 (omega_ord _) old) (l'.up (omega_ord _) jt.lg.copies) r₀
  exact .inr ⟨_,_,_,rfl,b₀,lv',heat.parent s (jt.actual s q) g₀ l' n₀
    (fun a => ne (jt.src.inj (a ▸ d₀) jt.cut)) ((jt.warm_iff s hot ls heat d₀ ne).mp warm) r₁' nf e⟩

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
