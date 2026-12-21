import OneYTruth.WeakTR.PortDivideVisible

/-! Pair each visible kind with the new mark from its own sibling in the original split. -/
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
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (vis : Frame e p₁ f' l₁) (raw : Frame d p₀ f l₀)
    (au : Audience k₀ D reds e p₁ l₁ d p₀ f l₀)
    (cut : D x' x) (ex : Exposed d p₀ l₀ x m)
include vis raw au

variable (sm : AddressMap x' e c b' g' e' h') (lg : AddressMap x d c a' g d' h)
    (lab : SiblingData l₀ g x m d' l₂)
include cut sm lg lab
omit raw

def RelabelAt (D : Class₂ A) (g l t v z : Obj A) :=
  ∃ i k j r w, lookup g (pair k i) v ∧ Kind l i j ∧ D v w ∧ MarkAt t w r ∧ z = pair j r

omit vis au cut sm lg lab in
theorem relabelAt_low (low : WRel D) (g₀ : Shown B Γ p) (l₀ : Shown B Γ q) (t₀ : Shown B Γ l) (v₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => RelabelAt D (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).entry ((h2.comp ((m3.trans (m4.trans m5)).ground B)).pair (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B))) (v₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B))))
      (Defined.and (kind_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans m5))).ground B)) (h3.comp ((m4.trans m5).ground B)))
      (Defined.and (low (v₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) h5)
      (Defined.and (markAt_def s (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)) h5 (h4.comp (m5.ground B)))
      (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans m5)))).ground B)).eq ((h3.comp ((m4.trans m5).ground B)).pair (h4.comp (m5.ground B))))))))))


theorem Audience.new_marks :
    ∃ t, SiblingData l₁ g' x' m e' t ∧
      ∀ i j r, Twin D g' g i j → MarkAt l₂ j r → MarkAt t i r := by
  have win := au.spine.whole cut
  let P := RelabelAt (Twin D g' g) g' l₁ l₂
  have low : WRel P := fun v z =>
    relabelAt_low s (twin_low s win.low _ _) (.const _ _) (.const _ _) (.const _ _) v z
  have all : MapOn P e' := by
    intro v n
    obtain ⟨w,q⟩ := Twin.all sm lg win _ n
    obtain ⟨_,u⟩ := (lab.1.2 _ (Twin.ends sm lg q).2).exists
    obtain ⟨k,i,j,a,b,t⟩ := q
    obtain ⟨_,r,l⟩ := vis.mark (sm.coordinates a).2.1
    obtain ⟨_,_,_,z⟩ := lab.label s lg (lg.origin s b) u
    have mark : ∃ m, MarkAt l₂ w m := by
      rcases z with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> exact ⟨_,_,u⟩
    obtain ⟨m,h⟩ := mark
    refine ⟨pair r m,⟨_,_,_,_,_,a,⟨_,l⟩,⟨_,_,_,a,b,t⟩,h,rfl⟩,?_⟩
    rintro _ ⟨_,_,_,_,_,c,h',d,h'',rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order a c)
    obtain rfl := Twin.single sm lg win ⟨_,_,_,a,b,t⟩ d
    rw [Kind.unique vis.data.single h' ⟨_,l⟩,MarkAt.unique lab.1.single h'' h]
  obtain ⟨t,_,q⟩ := graph s low (finite_num s sm.size) all
  refine ⟨_,⟨q.total all,?_⟩,?_⟩
  · intro v z p
    obtain ⟨_,i,k,j,r,w,a,⟨u,l⟩,b,⟨y,h₀⟩,rfl⟩ := q.get.mp p
    obtain ⟨_,_,_,a',b',p⟩ := b
    obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order a a')
    obtain ⟨_,_,l',e⟩ := lab.label s lg (lg.origin s b') h₀
    refine ⟨_,_,_,_,a,l,?_⟩
    rcases e with ⟨n,z⟩|⟨eq,_,low,z⟩
    · obtain ⟨rfl,rfl⟩ := pair_split z
      obtain rfl := MarkAt.unique vis.data.single (au.label p ⟨_,l'⟩) ⟨_,l⟩
      exact .inl ⟨fun q => n (win.single (q ▸ p) win.cut),rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_split z
    subst_vars
    exact .inr ⟨win.injective sm p win.cut (sm.coordinates a).2.1 sm.first,_,low,rfl⟩
  intro v w r b h
  obtain ⟨_,l⟩ := ((q.total all).2 _ (Twin.ends sm lg b).1).exists
  obtain ⟨_,_,_,_,_,_,_,_,b',h',rfl⟩ := q.get.mp l
  obtain rfl := Twin.single sm lg win b b'
  obtain rfl := MarkAt.unique lab.1.single h h'
  exact ⟨_,l⟩

#print axioms Audience.new_marks

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
