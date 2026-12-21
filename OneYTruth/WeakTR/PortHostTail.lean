import OneYTruth.WeakTR.PortBindPortion

/-! Any local call to an old external port has original length exactly A. Private calls are foreign. -/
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

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

omit dv at₀ ord₀ q₀ q₁ in
theorem LocalAt.not_private (loc : LocalAt b f l₀ u) (q : lookup f u h)
    (p : AtPos h j (privateName t r)) : False := by
  rcases loc.2.2 _ _ _ q p with ⟨_,e⟩|⟨_,e|⟨_,e⟩⟩
  · exact private_ne _ _ _ e
  · exact tag₁₂ A (pair_split e).1
  exact tag₁₂ A (pair_split e).1

omit dv at₀ ord₀ q₁ in
theorem LocalAt.call (loc : LocalAt b f l₀ u) (t : Tender J a h j m z) : SizeAt f u b := by
  rcases t with ⟨_,⟨_,_,_,_,_,p,_⟩,_⟩|⟨_,h,_⟩
  · exact (loc.not_private q₀ ⟨_,_,p⟩).elim
  rcases h with p|p
  · exact ((loc.2.2 _ _ _ q₀ p).resolve_left
      (fun ⟨_,e⟩ => Outside.ne (.inl rfl) _ e)).1
  exact ((loc.2.2 _ _ _ q₀ p).resolve_left
    (fun ⟨_,e⟩ => Outside.ne (.inr (.inl rfl)) _ e)).1

theorem Display.tail : SameTail h' h := by
  obtain ⟨t,_,k⟩ := dv.letters at₀ ord₀ q₁ q₀
  by_cases n : mem u homes
  · have loc := (dv.rows.2.1 _ n).2.1
    constructor
    · intro j r out l
      obtain ⟨⟨_,p,w⟩,_⟩ := (loc.2.2 _ _ _ q₀ l).resolve_left
        (fun ⟨_,e⟩ => out.ne _ e)
      obtain rfl := dv.raw.full.single q₀ p
      obtain ⟨_,_,p⟩ := l
      exact t n _ _ (w.span p).2 out ⟨_,_,p⟩
    intro a b t r m
    obtain ⟨_,_,w⟩ := dv.raw.words.2 _ _ q₀
    exact (loc.not_private q₀ ⟨_,_,m,(w.limits m).2.1,.inr rfl⟩).elim
  exact k n
end

#print axioms Display.tail

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
