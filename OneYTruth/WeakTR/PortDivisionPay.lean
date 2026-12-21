import OneYTruth.WeakTR.PortDivisionView

/-! Sections 5.2 and 6.2. Each split pays for itself in one locked turn, with the very same finite multiplicity. -/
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

section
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

include rs₀ hs₀ ts₀ lab

theorem Division.display (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T)
    (bk : Bank cost T (zero A) Θ₀) :
    Display op cost k₀ (Twin D g' g) b bound Θ₀ cap
      d' p₂ W₀ l₂ homes' reds' tickets' e' p₃ W₁ l₃ :=
  ⟨div₀.tgt,div₀.localRows s rs₀ hs₀ dv.rows,
    div₀.ticketRows s rs₀ dv.staff hs₀ ts₀ dv.rows dv.bill mrk mrk' bk,
    div₀.staff s rs₀ dv.staff,sh.tgt.tables,div₀.audience s rs₀ sh dv cut lab,
    div₀.links s hs₀ ts₀ sh dv cut,div₀.sizes s rs₀ hs₀ ts₀ sh dv,
    div₀.letters s rs₀ hs₀ ts₀ sh dv,div₀.payload s rs₀ sh dv cut⟩
end

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

variable (first : mem (zero A) reds) (mrk : MarkedBy d l₀ top)
    (at₀ : D v u) (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A)
include first mrk


theorem Display.split_pay (r : SplitMove (tag₁ A) d p₀ f l₀ z) (mz : BoundedMarks top z) :
    Follows op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) z := by
  obtain ⟨x,m,c,lock,ex,a',g,d',h,p₂,W₀,l₂,rfl,pk,ed,wd,lab⟩ := r
  have lg := (packed_iff s).mp pk
  have raw := sibling_frame s dv.raw ex lg wd lab ed
  have div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂ :=
    ⟨dv.raw,ex,fun t => lock ⟨rfl,t⟩,lg,ed,wd,lab,raw⟩
  obtain ⟨x',cut⟩ := dv.audience.split_column dv.raw ex
  have vis := dv.visible s rs pos
  have ex' := dv.audience.exposed s vis dv.raw cut ex
  obtain ⟨b',g',e',l⟩ := layout s vis.size lg.copies (dv.audience.spine.ends cut).1
  obtain ⟨h',sm⟩ := l.addresses s
  obtain ⟨l₃,marks,links⟩ := dv.audience.new_marks s vis cut sm lg lab
  obtain ⟨p₃,ed'⟩ := sibling_edges s vis sm rs.frozen.closed rs.frozen.numbers
  obtain ⟨W₁,wd'⟩ := sibling_words s vis sm
  have view := sibling_frame s vis ex' sm wd' marks ed'
  have lock' : x' = zero A → c = zero A :=
    fun t => lock ⟨rfl,(dv.audience.is_zero vis dv.raw cut).mp t⟩
  have sh : Division e p₁ f' l₁ x' m c b' g' h' e' p₃ W₁ l₃ :=
    ⟨vis,ex',lock',sm,ed',wd',marks,view⟩
  obtain ⟨_,reds₀⟩ := replicate_set s lg reds
  obtain ⟨_,homes₀⟩ := replicate_set s lg homes
  obtain ⟨_,ticket₀⟩ := carry_tickets s lg tickets
  have k := div₀.display s reds₀ homes₀ ticket₀ sh dv cut links
    (rs.lift_marks s mrk) (rs.lift_marks s (BoundedMarks.unpack.mp mz)) rs.weights
  have m₀ := (dv.rows.2.1 _ (dv.rows.1 _ first)).1
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,(reds₀ _).mpr ⟨_,_,lg.original s m₀,first⟩,k,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr view,vis,.inl ⟨_,_,_,fun t => lock' t.2,ex',
      _,_,_,_,_,_,_,rfl,(packed_iff s).mpr sm,ed',wd',marks⟩⟩⟩

#print axioms Display.split_pay

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
