import OneYTruth.WeakTR.PortHeatBlueSizes

/-! A heat move leaves every nonreal segment of a nonseam column at its original endpoints, including private intervals. -/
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

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot


omit hot [Nonempty R] [Nonempty N] in
theorem HeatWord.nonreal (o : IsOrd r) (p : HeatWord r h k z w) (a : RealAbove z r)
    (ne : ∀ i, t ≠ Addr i) : mem (triple i j t) w ↔ mem (triple i j t) z := by
  obtain ⟨_,_,_,_,_,_,_,word,_,ht,u⟩ := p
  have heat := (heating_iff s).mp ht
  have low : ∀ i j, mem (triple i j t) z → mem i r ∧ mem j r := by
    intro i j q
    obtain ⟨_,m,b⟩ := word.limits q
    rcases SetTree.Build.compare _ _ (Le.ord b word.finish) o with l|l
    · exact ⟨o.1 _ l _ m,l⟩
    obtain ⟨_,e⟩ := a j t ⟨_,_,q,m,.inr rfl⟩ (l.symm.imp id Eq.symm)
    exact (ne _ e).elim
  constructor
  · intro l
    obtain ⟨_,_,_,q,v,w,h⟩ := u.spec.mp l
    rcases h with ⟨_,_,_,e,_⟩|⟨_,rfl⟩
    · exact (ne _ e).elim
    obtain ⟨li,lj⟩ := low _ _ q
    obtain rfl := heat.single v (.inl ⟨li,rfl⟩)
    obtain rfl := heat.single w (.inl ⟨lj,rfl⟩)
    exact q
  intro q
  obtain ⟨li,lj⟩ := low _ _ q
  exact u.spec.mpr ⟨_,_,_,q,.inl ⟨li,rfl⟩,.inl ⟨lj,rfl⟩,.inr ⟨ne,rfl⟩⟩

omit hot [Nonempty R] [Nonempty N] in
theorem HeatWord.tails (o : IsOrd r) (p : HeatWord r h k z w) (a : RealAbove z r) :
    SameTail z w ∧ SameTail w z := by
  have q := fun i j t n => HeatWord.nonreal (i:=i) (j:=j) (t:=t) s o p a n
  refine ⟨⟨?_,fun _ _ _ _ => (q _ _ _ (private_ne _ _)).mp⟩,
    ⟨?_,fun _ _ _ _ => (q _ _ _ (private_ne _ _)).mpr⟩⟩
  · rintro i t n ⟨_,_,m,l⟩
    exact ⟨_,_,(q _ _ _ n.ne).mp m,l⟩
  rintro i t n ⟨_,_,m,l⟩
  exact ⟨_,_,(q _ _ _ n.ne).mpr m,l⟩

theorem Burn.tails (p : Image g k y v) (pl : k = zero A ∨ y ≠ x)
    (q : lookup f y z) (q' : lookup W₀ v w) : SameTail z w ∧ SameTail w z := by
  have n := (hot.map.coordinates p).2.1
  rcases (hot.wd.get hot.map p).mp q' with ⟨_,a⟩|⟨nk,⟨e,_⟩|⟨_,_,a,b⟩⟩
  · obtain rfl := hot.src.full.single q a
    exact ⟨.refl _,.refl _⟩
  · obtain rfl := pl.resolve_right (fun h => h e)
    exact (SetTree.irrefl _ nk).elim
  obtain rfl := hot.src.full.single q a
  rcases b with ⟨u,h⟩|⟨_,t⟩
  · exact HeatWord.tails s hot.ord h (Warm.real hot.src hot.fire (hot.old n) u q)
  exact ⟨.moved t,.forward t⟩

#print axioms Burn.tails

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
