import OneYTruth.WeakTR.PortBlockDue

/-! Ordinary copies lift the complete old chain at any positive row, even when it crosses the cut. -/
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


structure OrdinaryCopy (d p f l u x j c t a g h e q w r : Obj A)
    : Prop extends BlockCopy d p f l u x c a g h e q w r where
  hit : Link f j u x
  lst : ListAt f u x j c t
  built : Builds f g h t x u e w

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OrdinaryCopy.inp : Input f d x u j c t := pay.src.input pay.hit pay.lst

theorem OrdinaryCopy.steps : Repeated f W₀ h x u j c d :=
  (pay.inp.actual s pay.map pay.built).repeated s

theorem OrdinaryCopy.sizes (p : Image h k y v) : SizeAt W₀ v z ↔ SizeAt f y z :=
  pay.inp.size_image s pay.map pay.built p

theorem OrdinaryCopy.places (p : Image h k y v) : HasPlace W₀ i v ↔ HasPlace f i y := by
  constructor
  · rintro ⟨_,_,l,_,_,e⟩
    obtain ⟨_,_,w⟩ := pay.tgt.words.2 _ _ l
    exact SizeAt.place ((pay.sizes s p).mp ⟨_,l,w⟩) (w.span e)
  rintro ⟨_,_,l,_,_,e⟩
  obtain ⟨_,_,w⟩ := pay.src.words.2 _ _ l
  exact SizeAt.place ((pay.sizes s p).mpr ⟨_,l,w⟩) (w.span e)

theorem OrdinaryCopy.row_path (p : Image h k y v) (q : Image h k z w)
    (l : HasPlace f i y) (a : Trace (Link f i) y z) : Trace (Link W₀ i) v w := by
  obtain ⟨n,m,_⟩ := (pay.map.eq _ _ _).mp p
  have row := pay.src.words.row s pay.src.prior pay.map.ord i
  refine ((pay.steps s).bridges s (l.pos pay.src.words) (l.ord pay.src.words)).path s n m ?_ p q
  have low : Internal (Link f i) u :=
    fun _ _ a b => pay.map.ord.1 _ a _ (pay.src.prior _ _ _ b).2
  exact a.induct s (S:=Trace (BelowAt f u i) y) low m
    (fun x => trace_low s row.low (.const _ _) x) (.refl _ _)
    (fun _ _ m e t => t.trans (.edge ⟨m,e⟩))

theorem OrdinaryCopy.peak (p : Image h k y v) (q : Image h k z w)
    (l : HasPlace f i y) (a : Peak f i y z) : Peak W₀ i v w := by
  obtain ⟨tr,o,_,t,r⟩ := a
  exact ⟨pay.row_path s p q l tr,o,_,(pay.sizes s q).mpr t,r⟩

#print axioms OrdinaryCopy.peak

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
