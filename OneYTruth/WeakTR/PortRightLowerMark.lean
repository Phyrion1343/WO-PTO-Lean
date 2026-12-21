import OneYTruth.WeakTR.PortRightSibling

/-! A direct gate is erased inside each new history, so all copied hosts carry the same smaller mark. -/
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

def LowerAt (l g x b v z : Obj A) :=
  ∃ k i t j, Image g k i v ∧ lookup l i (pair t j) ∧
    ((i ≠ x ∧ z = pair t j) ∨ (i = x ∧ z = pair t b))

theorem lower_at_rel (l g x b : Obj A) : WRel (LowerAt l g x b) := by
  intro X Γ p q v₀ z₀
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (im_low s (Expr.const _ g) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (v₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))
      (Defined.and (Defined.arithmetic s ((Expr.const _ l).entry (h2.comp ((m3.trans m4).ground B)) ((h3.comp (m4.ground B)).pair h4)))
      (Defined.or (Defined.and ((Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).eq (Expr.const _ x)))).neg
          (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h3.comp (m4.ground B)).pair h4))))
        (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans m4).ground B)).eq (Expr.const _ x)))
          (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h3.comp (m4.ground B)).pair (Expr.const _ b)))))))))

theorem lower_label (frm : Frame d p₀ f l₀) (sm : AddressMap x d c a g e h) (l : mem b m) :
    ∃ w, SiblingData l₀ g x m e w ∧ ∀ k v, Image h k x v → MarkAt w v b := by
  have on₀ : MapOn (LowerAt l₀ g x b) e := by
    intro v n
    obtain ⟨_,q⟩ := (sm.pos.onto _).mp n
    obtain ⟨k,i,rfl,_,a₀,_⟩ := (sm.tiles _).mp (sm.pos.domain.domain q)
    obtain ⟨j,t,r⟩ := frm.mark a₀
    have single : ∀ z, LowerAt l₀ g x b v z →
        (i ≠ x → z = pair t j) ∧ (i = x → z = pair t b) := by
      rintro z ⟨_,_,_,_,p,u,h⟩
      obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order q p)
      obtain ⟨rfl,rfl⟩ := pair_split (frm.data.single r u)
      rcases h with ⟨l,rfl⟩|⟨e,rfl⟩
      · exact ⟨fun _ => rfl,fun e => (l e).elim⟩
      exact ⟨fun l => (l e).elim,fun _ => rfl⟩
    by_cases eq : i = x
    · exact ⟨_,⟨_,_,_,_,q,r,.inr ⟨eq,rfl⟩⟩,fun z h => (single _ h).2 eq⟩
    exact ⟨_,⟨_,_,_,_,q,r,.inl ⟨eq,rfl⟩⟩,fun z h => (single _ h).1 eq⟩
  obtain ⟨w,_,k⟩ := Forest.graph s (lower_at_rel s l₀ g x b) (finite_num s sm.size) on₀
  refine ⟨_,⟨k.total on₀,?_⟩,?_⟩
  · intro i z p
    obtain ⟨_,_,_,_,_,v,q,r⟩ := k.get.mp p
    exact ⟨_,_,_,_,v,q,r.imp_right (fun t => ⟨t.1,_,l,t.2⟩)⟩
  intro j v p
  obtain ⟨_,_,r⟩ := frm.mark sm.first
  exact ⟨_,k.get.mpr ⟨sm.bound s p,_,_,_,_,sm.block p (.inr rfl),r,.inr ⟨rfl,rfl⟩⟩⟩
#print axioms lower_label

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
