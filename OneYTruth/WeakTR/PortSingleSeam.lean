import OneYTruth.WeakTR.PortSingleWarm

/-! The new seam points to the preceding copy of its owner. Combine the three possible locations of a column. -/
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
theorem JointStep.head_rows (p : Image h k x v) (q : Image g' k x' w)
    (pos : mem (zero A) k) :
    ReadColumn ht₀ M ι₁ (Twin D g g') W₀ l₂ v w := by
  have l := (jt.lg.coordinates q).1
  have n := (jt.lg.coordinates q).2.1
  have t := jt.actual s q
  have k₀ := l.up (omega_ord _) jt.mv.small
  obtain ⟨k',h₀⟩ := precedes k₀ pos
  have l' : Le k' c := .inl (l.down jt.sm.count h₀.1)
  obtain ⟨i',p'⟩ := jt.sm.full l' jt.sm.first
  obtain ⟨j',a',b'⟩ := jt.new_leg s jt.cut p' l' jt.sm.first
  have o := hot.count p
  have o' := member_ord o h₀.1
  obtain ⟨a,plus₀,fin⟩ := finite_add s ht₀ (jt.height_fin hot) (l'.up (omega_ord _) jt.mv.small)
  obtain ⟨b₀,plus₁,fin'⟩ := finite_add s ht₀ heat.fin k₀
  obtain ⟨⟨_,z,y⟩,owned⟩ := hot.head s p h₀ p' plus₀
  obtain ⟨a₀,pr,fin₀⟩ := finite_add s ht₀ heat.fin (l'.up (omega_ord _) jt.mv.small)
  have t₁ := pr.next s plus₁ h₀ o
  have t₂ := add_later s ht₀ ls (jt.height_fin hot) (l'.up (omega_ord _) jt.mv.small) pr plus₀
  obtain rfl := later_same t₁ t₂ plus₁.ord plus₀.ord
  have path := (jt.src.path_iff s jt.low jt.cut jt.cut
    (.lift heat.pos ls) hot.ord heat.fin).mp (.refl _ _)
  have st := (heat.values s t l n heat.stats).1 path _ plus₁
  refine ⟨_,_,_,z,y,st,.inl ⟨.inl ((kind_image s hot.map hot.lab p).mpr hot.fire.owner),rfl⟩,?_⟩
  intro i v' m
  have pl := HasPlace.span ⟨_,_,z,m⟩ hot.tab.words ⟨_,z,y⟩
  have jf := Le.up pl.2 (omega_ord _) fin
  obtain ⟨j,r₀⟩ := Slide.total s hot.ord o' hot.positive (member_ord (omega_ord _) jf)
  have pl' := (r₀.in_port s o' hot.positive (ShiftRow.up s plus₀ hot.ord)).mp pl
  have hit := ((hot.fire.address hot.src) j _).mpr ⟨pl',rfl⟩
  obtain ⟨_,_,q₀,lv,leg⟩ := jt.src.at_real jt.last hit
  obtain rfl := jt.src.single q₀ jt.cut
  obtain ⟨_,lv',slide,fin₁⟩ := lv.slide s ht₀ ls heat.pos (jt.height_fin hot)
    (Le.up pl'.2 (omega_ord _) (jt.height_fin hot)) (l'.up (omega_ord _) jt.mv.small) r₀
  have e := y.unique m ((Link.address hot.tab.words z).mp ((owned _ _).mpr ⟨pl,rfl⟩))
  exact .inr ⟨_,_,_,e,a',lv',heat.seam s t b' l h₀ slide fin₁ leg⟩

theorem JointStep.hot_rows (p : Twin D g g' v w) :
    ReadColumn ht₀ M ι₁ (Twin D g g') W₀ l₂ v w := by
  obtain ⟨k,i,j,p,q,d₀⟩ := p
  have t := jt.sm.origin s p
  rcases at_zero (hot.count t) with eq|pos
  · refine jt.side_rows s hot ls heat t q (.inl eq.symm) ?_ d₀
    intro z z' u v
    obtain ⟨tr,r⟩ := hot.fixed s t u (.inl eq.symm)
    exact hot.tab.full.single r v ▸ tr
  by_cases ne : i = x
  · subst i
    obtain rfl := jt.src.single d₀ jt.cut
    exact jt.head_rows s hot ls heat t q pos
  by_cases warm : Warm f l₀ r x i
  · exact jt.warm_rows s hot ls heat t q warm d₀
  exact jt.side_rows s hot ls heat t q (.inr (mt (jt.warm_iff s hot ls heat d₀ ne).mpr warm))
    (fun _ _ a b => hot.cold s t a b warm ne) d₀

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
