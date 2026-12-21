import OneYTruth.WeakTR.PortMirrorCopy

/-! Original and shifted words in sibling copies and real payments. -/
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


variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win
variable {host : Obj A} (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
include src raw col

omit raw in
omit [Nonempty R] in
theorem Mirrored.original (m : Le i u) (p : D i j) (r : lookup f i w)
    (q : lookup f' j z) :
    ∃ c, Word (zero A) c w ∧ Word (zero A) c z ∧ Reflects (Twin D g g') lib base w z := by
  obtain ⟨_,a,b,y⟩ := col.word p r q
  refine ⟨_,a,b,y.changeMap a ?_⟩
  rintro i' j' n ⟨k,h⟩
  exact Twin.initial s sm lg win n (m.down sm.ord (src.prior _ _ _ ⟨_,r,h⟩).2)

theorem Mirrored.shift (l : Le i u) (r : Le j u') (n : Le k a) (p : D i j)
    (v : lookup f i w) (v' : lookup f' j w')
    (q : Transport Eq (Image h k) w y) (q' : Transport Eq (Image h' k) w' z) :
    ∃ c, Word (zero A) c y ∧ Word (zero A) c z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨_,_,f₀⟩ := src.words.2 _ _ v
  exact ⟨_,col.motion s sm lg win src raw l r n p v v' (unchanged f₀.finish)
    (fun _ _ _ _ _ _ _ => rfl) f₀ (fun x y => Defined.arithmetic s (x.eq y)) q q'⟩

omit src raw col sm lg win in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.lists {d e : Obj A}
    (src : Frame d p₀ f l₀) (col : Mirrored D lib base host d p₀ f l₀ e p₁ f' l₁)
    (end₀ : D i z) (cut : D x y) (list : ListAt f' z y j a t) : ListAt f i x j a t := by
  refine ⟨list.1,?_,list.2.2⟩
  intro w k
  obtain ⟨_,_,rfl,h,r,l,p⟩ := list.2.1 _ k
  refine ⟨_,_,rfl,h,r,l,?_⟩
  intro v g
  obtain ⟨_,w,c⟩ := col.back src.tables end₀ (p v g) (col.off cut)
  exact col.inj src.tables c cut ▸ w

#print axioms Mirrored.shift

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
