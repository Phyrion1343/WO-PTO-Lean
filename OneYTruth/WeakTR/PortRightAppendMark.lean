import OneYTruth.WeakTR.PortRightErased

/-! Installing the new nonempty suffix when a genuine b at row one pays a visible child. -/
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
variable (bd : Board (ht₀:=ht₀) M ι₀ K D J d p₀ f l₀)
include bd

theorem Board.install (low : WRel D) (last : D u u')
    (fr : Frozen ht₀ M ι₀ ι₁ u') (ed : lookup p₀ u i) (host : D i x)
    (lab : DeltaLabels p₀ l₀ u m l₁) (tgt : Frame u p₁ W₀ l₁)
    (p : Receipt ht₀ M ι₁ K x u' (width ht₀ A M ι₁) m) :
    Stock ht₀ M ι₁ K (Trim D u) (Refile J x u' (width ht₀ A M ι₁)) l₁ (width ht₀ A M ι₁) := by
  have old := bd.prune s low last fr.fin
  have tip := bd.clean s low last fr.fin
  have n := bd.mt.frm.tree.back tip.1.1 ed
  have prev := tip.parent ed
  have now : MarkAt l₁ i m := by
    obtain ⟨_,t⟩ := prev
    exact ⟨_,lab.get.mpr ⟨n,_,_,t,.inl ⟨ed,rfl⟩⟩⟩
  have keep : ∀ {j w}, mem j u → j ≠ i → MarkAt l₀ j w → MarkAt l₁ j w := by
    rintro j w h ne ⟨_,t⟩
    exact ⟨_,lab.get.mpr ⟨h,_,_,t,.inr ⟨fun r => ne (bd.mt.frm.tree.single r ed),rfl⟩⟩⟩
  have gap : ∀ {y t e}, Filed J y t e → y ≠ x := by
    rintro y t e k rfl
    obtain ⟨j,w,q,l,r,_⟩ := bd.stock.ticket k
    obtain rfl := bd.mt.inj q host
    obtain rfl := l.unique bd.mt.frm.data.single prev
    exact SetTree.irrefl _ r.cost.2
  have o := numeral_ord A ((widthNo ht₀ M).app ι₁)
  refine ⟨refile_single bd.stock.single,?_,?_,?_⟩
  · rintro y z (⟨rfl,_,rfl⟩|⟨ne,k⟩)
    · exact ⟨_,_,_,_,rfl,⟨n,host⟩,now,p,.inr rfl⟩
    obtain ⟨_,_,_,_,rfl,q,j,r,l⟩ := old.read k
    exact ⟨_,_,_,_,rfl,q,keep q.1 (fun b => ne (bd.mt.single (b ▸ q.2) host)) j,
      r.hold fr l,l.chain fr.bound o⟩
  · intro j y w q k r
    by_cases b : j = i
    · subst j
      obtain rfl := bd.mt.single q.2 host
      exact ⟨_,.inl ⟨rfl,p.bounds.2.1,rfl⟩⟩
    obtain ⟨_,s₀⟩ := bd.mt.frm.mark (bd.mt.ends q.2).1
    obtain rfl := k.unique tgt.data.single (keep q.1 b s₀)
    obtain ⟨_,_,k⟩ := old.opened q s₀ r
    exact ⟨_,.inr ⟨gap k,k⟩⟩
  intro y l q
  rcases SetTree.Build.compare _ _ (member_ord o q) p.begin_ord with r|r|r
  · rcases old.cover l r with b|⟨_,_,_,k,n',r'⟩
    · exact .inl b
    exact .inr ⟨_,_,_,.inr ⟨gap k,k⟩,n',r'⟩
  · exact .inr ⟨_,_,_,.inl ⟨rfl,p.bounds.2.1,rfl⟩,.inr r.symm,q⟩
  exact .inr ⟨_,_,_,.inl ⟨rfl,p.bounds.2.1,rfl⟩,.inl r,q⟩
#print axioms Board.install

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
