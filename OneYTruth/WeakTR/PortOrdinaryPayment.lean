import OneYTruth.WeakTR.PortOrdinaryView

/-! Ordinary payment in §6.2, with arbitrary individual seams and a potentially limit final position. -/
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

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay

variable {t' : Obj A}
variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (can : CanPay f l₀ u j) (lift : LiftList b homes tickets u t t')
include sh dv

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)


include rs₀ hs₀ ts₀ can lift rs cut last₀

theorem OrdinaryCopy.display (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) :
    Display op cost k₀ (Twin D g' g) b bound Θ₀ cap
      d' p₂ W₀ l₂ homes' reds' tickets' e' p₃ W₁ l₃ :=
  ⟨pay.tgt,pay.localRows s rs₀ hs₀ dv.rows,
    pay.ticketRows s rs₀ hs₀ ts₀ dv.rows dv.bill dv.staff (dv.audience.not_asleep last₀)
      mrk mrk' rs.weights,
    pay.staff s rs₀ dv.staff (dv.audience.not_asleep last₀),sh.tgt.tables,
    pay.audience s rs₀ sh.map sh.ed sh.lab dv sh.src cut last₀,
    pay.links s hs₀ ts₀ sh dv cut last₀ can lift rs,
    pay.sizes_view s rs₀ hs₀ ts₀ sh dv,
    pay.letters s rs₀ hs₀ ts₀ sh dv cut can lift rs,
    pay.payload s rs₀ sh dv cut last₀⟩
end

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

theorem Reserve.ordinary_payment (pos : mem (zero A) b) :
    MovesPaid op cost K k₀ b top bound Θ₀ cap PositivePay := by
  intro D d p₀ f l₀ homes reds tickets e p₁ f' l₁ v u z dv first mrk at₀ tip ne mv _ mz
  obtain ⟨x,j,t,c,can,hit,lock,n,lst,t₀⟩ := mv
  obtain ⟨a',g,d',h,lg,p₂,W₀,l₂,rfl,ed,wd,lab⟩ := t₀.unpack s lst
  have raw := (dv.raw.input hit lst).frame s lg wd lab dv.raw ed
  have root := dv.raw.targets.target hit
  have pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂ :=
    ⟨⟨dv.raw,tip,root,dv.raw.path _ _ _ hit,lg,ed,.inr (.inl ⟨_,wd⟩),lab,raw⟩,hit,lst,wd⟩
  obtain ⟨x',cut⟩ := dv.audience.ordinary dv.raw (pay.old lg.first) root
  obtain ⟨j',ep⟩ := dv.bill.endpoint dv.raw rs.coords (link_place hit)
  have vis := dv.visible s rs pos
  have tip' := dv.audience.bare s vis dv.raw at₀ tip
  have can' := dv.end_pay s rs at₀ can hit ep
  have hit' := dv.end_link s rs at₀ cut can hit ep
  obtain ⟨t',lst',lift⟩ := dv.pay_list s rs pos at₀ cut can hit ep lst
  obtain ⟨e',g',h',b',p₃,W₁,l₃,sm,ed',wd',lab',view⟩ :=
    vis.pay s rs.frozen.closed rs.frozen.numbers hit' lst'
  have sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃ :=
    ⟨⟨vis,tip',vis.targets.target hit',vis.path _ _ _ hit',sm,ed',.inr (.inl ⟨_,wd'⟩),lab',view⟩,
      hit',lst',wd'⟩
  obtain ⟨_,reds₀⟩ := replicate_set s lg reds
  obtain ⟨_,homes₀⟩ := replicate_set s lg homes
  obtain ⟨_,ticket₀⟩ := carry_tickets s lg tickets
  have k := pay.display s reds₀ homes₀ ticket₀ sh dv cut at₀ can lift rs
    (rs.lift_marks s mrk) (rs.lift_marks s (BoundedMarks.unpack.mp mz))
  have z₀ := (at_zero lg.ord).resolve_left (Ne.symm ne)
  have lock' : ¬(tag₁ A = tag₁ A ∧ x' = zero A ∧ j' = tag₁ A) :=
    fun t => lock ⟨rfl,(dv.audience.is_zero vis dv.raw cut).mp t.2.1,
      (dv.at_one s rs pos hit ep).mp t.2.2⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,(reds₀ _).mpr ⟨_,_,lg.original s z₀,first⟩,k,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr view,vis,.inr ⟨_,tip',
      fun h => ne ((dv.audience.is_zero vis dv.raw at₀).mp h.2),
      .inl (.inr (.inl ⟨_,_,_,_,can',hit',lock',n,lst',
        _,_,_,_,_,lst',(packed_iff s).mpr sm,_,_,_,rfl,ed',wd',lab'⟩))⟩⟩⟩

#print axioms Reserve.ordinary_payment

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
