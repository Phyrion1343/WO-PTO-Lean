import OneYTruth.WeakTR.PortDivisionLinks

/-! Transport the sizes, private intervals and all chip and exit addresses in the two sibling copies. -/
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


variable (div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂)
include div₀

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)

variable (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : Division e p₁ f' l₁ x' m c b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x)
    (lab : ∀ i j r, Twin D g' g i j → MarkAt l₂ j r → MarkAt l₃ i r)
include sh dv cut

include rs₀
section
include hs₀ ts₀
omit cut

theorem Division.sizes :
    RowSizes (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ l₃ := by
  rintro v w ⟨k,i,y,a,b,p⟩ q
  have n := (sh.map.coordinates a).1
  have rp := div₀.rep s n
  have vp := sh.rep s n
  have u := sh.map.origin s a
  have t := div₀.map.origin s b
  obtain ⟨r,h,g⟩ := dv.sizes p ((rp.ordinary div₀.src div₀.tgt t).mp q)
  unfold Blue at h ⊢
  simp_rw [hs₀.at_image s div₀.map t,rs₀.at_image s div₀.map t,
    vp.kinds sh.src sh.tgt u,rp.kinds div₀.src div₀.tgt t,
    vp.sizes sh.src sh.tgt u,rp.sizes div₀.src div₀.tgt t,ts₀.coord t]
  exact ⟨r,h,g⟩

theorem Division.letters :
    RowLetters (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ := by
  rintro v w f₀ f₁ ⟨k,i,y,a,b,p⟩ q l r
  have n := (sh.map.coordinates a).1
  have rp := div₀.rep s n
  have u := sh.map.origin s a
  have t := div₀.map.origin s b
  obtain ⟨_,h₀⟩ := sh.src.word (sh.map.coordinates a).2.1
  obtain ⟨_,h₁⟩ := div₀.src.word (div₀.map.coordinates b).2.1
  have left := SameTail.forward (sh.change s u h₀ l)
  have right := SameTail.moved (div₀.change s t h₁ r)
  obtain ⟨al,ar,ag⟩ := dv.letters p ((rp.ordinary div₀.src div₀.tgt t).mp q) h₀ h₁
  simp_rw [hs₀.at_image s div₀.map t,rs₀.at_image s div₀.map t,
    rp.sizes div₀.src div₀.tgt t,ts₀.coord t]
  exact ⟨fun h i z j o q => left.1 _ _ o (al h i z j o (right.1 _ _ o q)),
    fun h x e sz c j m => left.1 _ _ (.inr (.inl rfl)) (ar h x e sz c j m),
    fun h => (left.trans (ag h)).trans right⟩
end

theorem Division.payload : Payload (Twin D g' g) bound reds' p₂ l₂ W₁ l₃ := by
  have sp := dv.audience.spine
  have win := sp.whole cut
  constructor
  · rintro i y j x r ⟨k,u,v,l,a,p⟩ t h₀ q
    have n := (sh.map.coordinates l).1
    have vp := sh.rep s n
    have m := sh.map.origin s l
    have z := div₀.map.origin s a
    obtain ⟨_,o,bel⟩ := div₀.pull_chip s z h₀
    obtain ⟨_,b⟩ := dv.audience.ordinary dv.raw ((div₀.map.eq _ _ _).mp o).2.1 (.inl bel.owner)
    have j₀ := Twin.reverse s sh.map div₀.map win b o t (sp.ends b).1
    obtain ⟨hot,cold⟩ := dv.payload.1 p b bel
      (((div₀.rep s n).kinds div₀.src div₀.tgt z).mp q)
    unfold ChipView
    rw [rs₀.at_image s div₀.map o]
    constructor
    · intro r
      obtain ⟨q,w,l⟩ := hot r
      exact ⟨vp.kind m q,vp.size m w,vp.owned m j₀ l⟩
    intro r
    obtain ⟨q,_,⟨e,_,b,l⟩,w,z⟩ := cold r
    exact ⟨vp.kind m q,_,⟨e,_,vp.size j₀ b,l⟩,vp.size m w,vp.owned m j₀ z⟩
  rintro i y j x ⟨k,u,v,l,a,p⟩ t h₀ q
  have n := (sh.map.coordinates l).1
  have vp := sh.rep s n
  have m := sh.map.origin s l
  have z := div₀.map.origin s a
  obtain ⟨_,o,bel⟩ := div₀.pullT s z h₀
  obtain ⟨_,b⟩ := dv.audience.ordinary dv.raw ((div₀.map.eq _ _ _).mp o).2.1 (.inl bel.owner)
  have j₀ := Twin.reverse s sh.map div₀.map win b o t (sp.ends b).1
  obtain ⟨q,w,l⟩ := dv.payload.2 p b bel
    (((div₀.rep s n).kinds div₀.src div₀.tgt z).mp q)
  exact ⟨vp.kind m q,vp.size m w,vp.owned m j₀ l⟩

#print axioms Division.sizes
#print axioms Division.letters
#print axioms Division.payload

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
