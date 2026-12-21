import OneYTruth.WeakTR.PortRightInitial

/-! Reading words back as edges in both directions. There is no implicit high outside port. -/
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
variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

section
omit s [Nonempty R] [Nonempty O]
theorem Matches.ordinary (u : Ordinary l₀ i) : Kind l₀ i (normal A) := by
  rcases u with k|k
  · exact k
  obtain ⟨_,a⟩ := k
  obtain ⟨_,p⟩ := mt₀.all _ (mt₀.frm.data.domain a)
  obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := mt₀.rows p
  have u : Kind l₀ i (solid A) := ⟨_,a⟩
  rcases b with ⟨n|n,_⟩|⟨q,_⟩
  · exact n
  · exact (Ordinary.off_exit mt₀.frm.data.single (.inr u) n rfl).elim
  exact (Ordinary.off_chip mt₀.frm.data.single (.inr u) q rfl).elim

theorem Matches.inj (a : D i x) (b : D j x) : i = j := by
  rcases SetTree.Build.compare _ _ (member_ord mt₀.frm.tree.ord (mt₀.ends a).1)
      (member_ord mt₀.frm.tree.ord (mt₀.ends b).1) with l|l|l
  · exact (SetTree.irrefl _ ((mt₀.order a b).mp l)).elim
  · exact l
  exact (SetTree.irrefl _ ((mt₀.order b a).mp l)).elim

theorem Matches.not_base (a : D i x) : x ≠ slot A 3 := by
  rintro rfl
  exact opposite (numeral_ord _ _) (mt₀.ends a).2.1 ((slot_lt A 3 7).mpr (by decide))

theorem Matches.at_real (t : D i x) (p : Link f r i j) :
    ∃ y, D j y ∧ Leg M ι₀ r x y := by
  obtain ⟨_,_,_,_,c,_,_,_,_,v⟩ := mt₀.rows t
  rcases v _ _ ((Link.address mt₀.frm.words c).mp p) with ⟨e,_⟩|⟨_,_,e,q,h⟩
  · exact (tag₀₂ A (pair_split e).1).elim
  obtain rfl := (pair_split e).2
  exact ⟨_,q,h⟩

theorem Matches.leg (t : D i x) (g : D j y) (p : mem (zero A) r) :
    Leg M ι₀ r x y ↔ Link f r i j := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,a,b,l,st,_,q⟩ := mt₀.rows t
    obtain ⟨_,_,_,k⟩ := b.reads r ⟨p,l.2 _ (h.bounds ht₀ (mt₀.ends t).2.2 st).2⟩
    rcases q _ _ ⟨_,_,k⟩ with ⟨_,_,_,e⟩|⟨_,_,rfl,g',e⟩
    · exact (mt₀.not_base g (h.unique ht₀ e)).elim
    obtain rfl := h.unique ht₀ e
    obtain rfl := mt₀.inj g g'
    exact ⟨_,a,_,_,k⟩
  intro h
  obtain ⟨_,v,w⟩ := mt₀.at_real t h
  exact mt₀.single v g ▸ w
end
#print axioms Matches.leg

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
