import OneYTruth.WeakTR.PortRightFrozenSize

/-! An internal step consumes a smaller genuine history at exactly one visible host. -/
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

theorem Board.inner (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (v : D i x) (ex : Exposed d p₀ l₀ i m)
    (fr : Frozen ht₀ M ι₀ ι₁ u) (l : mem m' m)
    (n : StringAt ht₀ M ι₁ K x a (width ht₀ A M ι₁) m') :
    ∃ l', RightMove (Diagram d p₀ f l₀) (Diagram d p₀ f l') ∧
      Board (ht₀:=ht₀) M ι₁ K D (Refile J x a (width ht₀ A M ι₁)) d p₀ f l' := by
  obtain ⟨_,_,_,_,q,r⟩ := bd.expose s low p
  have t : Le a u := fr.fin.2 _ q.within
  have o := member_ord (numeral_ord _ _) fr.fin.1
  obtain ⟨_,mv,h,j,k⟩ := bd.mt.stay s ex l fr (fun i y g => t.down o (r i y g))
  exact ⟨_,mv,h,bd.reopen s low p v n (.inr rfl) j k h.frm.data.single
    (fun _ v₀ l => v₀.hold fr (l.chain t o))⟩

theorem Board.peeled (low : WRel D) (p : Filed J x a (width ht₀ A M ι₀))
    (v : D i x) (ex : Exposed d p₀ l₀ i m) (tip : Register.Later u (width ht₀ A M ι₀))
    (l : mem m' m) (n : StringAt ht₀ M ι₀ K x a u m') :
    ∃ l', Stock ht₀ M ι₀ K D (Refile J x a u) l' u ∧
      MarkAt l' i m' ∧ (∀ j w, j ≠ i → MarkAt l₀ j w → MarkAt l' j w) ∧
      Single (lookup l') := by
  obtain ⟨l',h,k,_⟩ := single_split s bd.mt.frm ex l
  obtain ⟨t,r⟩ := ex.2.1
  have one : MarkAt l' i m' := ⟨_,h.get.mpr ⟨ex.inside bd.mt.frm,_,_,r,.inl ⟨rfl,rfl⟩⟩⟩
  have same : ∀ j w, j ≠ i → MarkAt l₀ j w → MarkAt l' j w := by
    rintro j w ne ⟨_,a⟩
    exact ⟨_,h.get.mpr ⟨bd.mt.frm.data.domain a,_,_,a,.inr ⟨ne,rfl⟩⟩⟩
  exact ⟨_,bd.reopen s low p v n (.inl tip.1) one same k.data.single
    (fun _ v₀ _ => v₀),one,same,k.data.single⟩
#print axioms Board.inner
#print axioms Board.peeled

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
