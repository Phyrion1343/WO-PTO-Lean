import OneYTruth.WeakTR.PortHostTail

/-! A callable host has unchanged address indices throughout the word, including across colors. -/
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


variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (at₀ : D v u) (ord₀ : Ordinary l₀ u) (q₀ : lookup f u h) (q₁ : lookup f' v h')
include dv at₀ ord₀ q₀ q₁

variable (ob : IsOrd b)
    (available : mem u homes → SizeAt f u b)
include ob available

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

omit at₀ ord₀ q₀ q₁ in
theorem Display.fixed_host (p : Link f j u y) :
    Position b homes tickets u j i ↔ i = j := by
  by_cases n : mem u homes
  · exact Position.fixed ob (HasPlace.link p dv.raw.words (available n)).2
  exact Position.away n

omit ord₀ ob available q₀ q₁ in
theorem Display.addressed (p : Link f j u y) : ∃ i, D i y :=
  dv.audience.ordinary dv.raw (dv.raw.inside _ _ _ (dv.audience.spine.ends at₀).2 p)
    (dv.raw.targets.target p)

theorem Display.hosts : SameAddress D m h' h := by
  intro j _ i
  rw [← Link.address dv.tables.words q₁,dv.links at₀ ord₀]
  constructor
  · rintro ⟨_,_,t,l,q⟩
    obtain rfl := (dv.fixed_host ob available t).mp l
    exact ⟨_,(Link.address dv.raw.words q₀).mp t,q⟩
  rintro ⟨_,t,q⟩
  have l := (Link.address dv.raw.words q₀).mpr t
  exact ⟨_,_,l,(dv.fixed_host ob available l).mpr rfl,q⟩

omit q₀ q₁ in
theorem Display.host_edge (p : Link f j u x) : ∃ i, D i x ∧ Link f' j v i := by
  obtain ⟨_,r⟩ := dv.addressed at₀ p
  exact ⟨_,r,(dv.links at₀ ord₀).mpr ⟨_,_,p,(dv.fixed_host ob available p).mpr rfl,r⟩⟩
end

#print axioms Display.hosts

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
