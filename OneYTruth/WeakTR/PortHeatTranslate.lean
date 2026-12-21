import OneYTruth.WeakTR.PortHeatPlace

/-! All edges on a raised column, including edges at each inserted coordinate, read the translated old address. -/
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


theorem ShiftRow.id_zero (oc : IsOrd c) (pos : mem (zero A) c) (o : IsOrd i) :
    ShiftRow c (zero A) i i := by
  obtain ⟨_,p⟩ := ShiftRow.total s oc (zero_ord _) pos o
  exact (p.at_zero_copy s).symm ▸ p

theorem Slide.id_zero (p : Slide c (zero A) i j) : i = j := by
  rcases p with p|⟨_,_,a,_⟩
  · exact p.at_zero_copy s
  exact (SetTree.zero _ _ a).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slide.ord (p : Slide c k i j) (o : IsOrd i) : IsOrd j := by
  rcases p with p|⟨_,_,_,q⟩
  · exact p.ord o
  exact q.ord

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slide.below (p : Slide c k i j) (oc : IsOrd c) (l : mem i c) : i = j := by
  rcases p with (p|⟨_,_,_,_,q,_⟩)|⟨rfl,_⟩
  · exact p.2
  · exact (SetTree.irrefl _ (q.le.up oc l)).elim
  exact (SetTree.irrefl _ l).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slide.above (p : Slide c k i j) (h : mem c i) :
    ShiftRow c k i j := p.resolve_right (fun r => SetTree.irrefl _ (r.1 ▸ h))

theorem ShiftRow.over (ok : IsOrd k) (p : ShiftRow c k i j) (a : Plus c k v) (l : Le c i) :
    Le v j := by
  rcases p with ⟨m,rfl⟩|⟨_,_,b,_,_,q⟩
  · exact (opposite (a.le.ord a.ord) (.inl m) (l.resolve_right
      (by intro e; exact SetTree.irrefl _ (e ▸ m)))).elim
  obtain rfl := a.unique s ok b
  exact q.le

def Lifted (c k h f w d e : Obj A) :=
  ShiftRow c k d e ∧
  ∀ i j y, Slide c k i j → (Address w j y ↔ ∃ x, Address f i x ∧ Image h k x y)

theorem lift_heat (o : IsOrd k) (p : HeatWord c h k f w)
    (l : Word (zero A) d f) (r : Word (zero A) e w)
    (single : Single (Image h k)) (dom : OnLetters (Image h k) f) : Lifted c k h f w d e := by
  obtain ⟨_,_,g,t,_,_,_,q,u,ht₀,mv⟩ := p
  obtain rfl := word_length l q
  have ht := (heating_iff s).mp ht₀
  obtain ⟨_,y₀,a,b⟩ := ht.full ht.pivot.2 (.inr rfl)
  have edge : Raise c g t d y₀ := .inr ⟨_,a,b⟩
  have cm := (ht.embeds edge).cutsMap s (raise_low s _ _ _) ht.ord
  obtain rfl := word_length r (mv.word l r.finite cm single dom)
  have z := raise_shift s ht u edge
  refine ⟨z,?_⟩
  intro i j y v
  by_cases n : InPort i d
  · exact mv.address l (v.place s o ht u n) cm
  constructor
  · rintro ⟨_,_,a⟩
    exact (n ((v.in_port s o ht.pivot.1 z).mp (r.span a))).elim
  rintro ⟨_,⟨_,_,a⟩,_⟩
  exact (n (l.span a)).elim

#print axioms lift_heat

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
