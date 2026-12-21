import OneYTruth.WeakTR.PortPruneAudience

/-! Real and private segments on the retained columns, for both erasure and reset. -/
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


variable (cut : Prune d p₀ f l₀ u m p₂ W₀ l₂) (cuth : Within homes u homes')
    (cutr : Within reds u reds')

variable (sh : Prune e p₁ f' l₁ v m p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u)
include cut sh dv at₀

include cuth
section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

omit cut sh dv at₀ in
theorem Within.test (n : mem y u) : mem y homes' ↔ mem y homes := by
  rw [cuth,and_iff_left n]

omit cut sh dv at₀ in
theorem Within.place (n : mem y u) :
    Position b homes' tickets y i j ↔ Position b homes tickets y i j := by
  unfold Position
  rw [cuth.test n]

theorem Prune.links : RowLinks (Short D v) b homes' tickets W₀ l₂ W₁ := by
  intro i y j w p q
  have n := (dv.audience.spine.lt p.2 at₀).mp p.1
  rw [sh.link p.1,dv.links p.2 ((cut.ordinary n).mp q)]
  constructor
  · rintro ⟨_,_,l,t,h⟩
    have r := (dv.audience.spine.lt h p.2).mpr (dv.raw.prior _ _ _ l).2
    exact ⟨_,_,(cut.link n).mpr l,(cuth.place n).mpr t,sh.tgt.tree.ord.1 _ p.1 _ r,h⟩
  rintro ⟨_,_,l,t,_,h⟩
  exact ⟨_,_,(cut.link n).mp l,(cuth.place n).mp t,h⟩

include cutr

theorem Prune.sizes : RowSizes (Short D v) b bound homes' reds' tickets W₀ l₂ W₁ l₃ := by
  intro i y p q
  have n := (dv.audience.spine.lt p.2 at₀).mp p.1
  obtain ⟨r,h,k⟩ := dv.sizes p.2 ((cut.ordinary n).mp q)
  unfold Blue at h ⊢
  simp_rw [cuth.test n,cutr.test n,sh.size p.1,cut.size n,← sh.lab.kind p.1,← cut.lab.kind n]
  exact ⟨r,h,k⟩

theorem Prune.letters :
    RowLetters (Short D v) b bound homes' reds' tickets W₀ l₂ W₁ := by
  intro i y h w p q a t
  have n := (dv.audience.spine.lt p.2 at₀).mp p.1
  have l := (sh.wd.get.mp a).2
  obtain ⟨r,z,k⟩ := dv.letters p.2 ((cut.ordinary n).mp q) l (cut.wd.get.mp t).2
  simp_rw [cuth.test n,cutr.test n,cut.size n]
  exact ⟨r,z,k⟩
end

#print axioms Prune.letters
#print axioms Prune.sizes

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
