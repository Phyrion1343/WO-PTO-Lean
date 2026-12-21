import OneYTruth.WeakTR.PortRightJoint

/-! Both types of payment have the same bottom rule. The old terminal is used only on a positive seam. -/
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
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c a r b g e h b' g' e' h')
include jt

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.base_copy (l : Le k c) : CopyTo ht₀ M ι₀ k (slot A 3) (slot A 3) :=
  jt.mv.freeze ((jt.src.ends jt.cut).2.1.down
    (member_ord (numeral_ord A _) (jt.src.ends jt.cut).2.2)
    ((slot_lt A 3 7).mpr (by decide))) l

omit s [Nonempty R] [Nonempty O] in
theorem JointStep.side (p : D i j) (ok : k = zero A ∨ i ≠ x) : k = zero A ∨ j ≠ x' :=
  ok.imp_right (fun n eq => n (jt.src.inj (eq ▸ p) jt.cut))

theorem JointStep.bottom (ed : Forest.Edges p₀ g x u p₂) (path : Trace (lookup p₀) u x)
    (side : ∀ {k i v y w}, CopyTo ht₀ M ι₀ k i v → CopyTo ht₀ M ι₀ k y w →
      Le k c → mem i u' → (k = zero A ∨ i ≠ x') →
      Leg M ι₀ (zero A) i y → Leg M ι₁ (zero A) v w)
    (seam : ∀ {k k' v y w}, CopyTo ht₀ M ι₀ k x' v → CopyTo ht₀ M ι₀ k' y w →
      Le k c → Register.Later k' k → Leg M ι₀ (zero A) u' y → Leg M ι₁ (zero A) v w)
    (p : Twin D g g' i v) :
    Leg M ι₁ (zero A) v w ↔ ChildOf (Twin D g g') p₂ i w := by
  have all := Twin.all jt.sm jt.lg jt.win
  have goes : ∀ y, ChildOf (Twin D g g') p₂ i y → Leg M ι₁ (zero A) v y := by
    intro y h₀
    obtain ⟨k,j,j',t,q,b⟩ := p
    have l := (jt.sm.coordinates t).1
    have n := (jt.lg.coordinates q).2.1
    have z := jt.actual s q
    rcases h₀ with ⟨h₀,rfl⟩|⟨a₀,h₀,a₁⟩
    · obtain ⟨e₀,r⟩ := (jt.sm.root_tile s jt.src.frm.tree (jt.src.ends jt.last).1 path ed t).mp h₀
      exact side z (jt.base_copy l) l n (.inl e₀) ((jt.src.bottom b).mpr (.inl ⟨r,rfl⟩))
    rw [Encodes.eq ed] at h₀
    obtain ⟨_,_,t',c₀⟩ := h₀
    obtain ⟨rfl,rfl⟩ := pair_split (jt.sm.pos.injective jt.sm.order t t')
    rcases c₀ with ⟨ok,j₀,d₀,t₀⟩|⟨rfl,k₀,j₀,g₀,d₀,t₀⟩
    · obtain ⟨_,m⟩ := jt.win.all _ (jt.sm.coordinates t₀).2.1
      have a := Twin.forward s jt.sm jt.lg jt.win m (jt.sm.origin s t₀) a₁
      exact side z ((jt.mv.render s jt.lg).2 _ _ _ a) l n (jt.side b ok)
        ((jt.src.bottom b).mpr (.inr ⟨_,d₀,m⟩))
    obtain rfl := jt.src.single b jt.cut
    obtain ⟨_,m⟩ := jt.win.all _ (jt.sm.coordinates t₀).2.1
    have a := Twin.forward s jt.sm jt.lg jt.win m (jt.sm.origin s t₀) a₁
    exact seam z ((jt.mv.render s jt.lg).2 _ _ _ a) l g₀
      ((jt.src.bottom jt.last).mpr (.inr ⟨_,d₀,m⟩))
  refine ⟨?_,goes _⟩
  intro p₀'
  have t : ∃ w, ChildOf (Twin D g g') p₂ i w := by
    by_cases b : ∃ j, lookup p₂ i j
    · obtain ⟨j,l⟩ := b
      have m := l
      rw [Encodes.eq ed] at m
      obtain ⟨_,q⟩ := all _ (endpoints jt.sm _ _ m).2
      exact ⟨_,.inr ⟨_,l,q⟩⟩
    exact ⟨_,.inl ⟨fun j l => b ⟨_,l⟩,rfl⟩⟩
  obtain ⟨_,m⟩ := t
  rwa [p₀'.unique ht₀ (goes _ m)]
#print axioms JointStep.bottom

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
