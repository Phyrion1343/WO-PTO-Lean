import OneYTruth.WeakTR.PortSingleCopy

/-! Tail subdivision and genuine top payment preserve the one-group price invariant. -/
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
section
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

variable (first : AllRed d l₀ reds) (mrk : MarkedBy d l₀ top)
    (at₀ : D v u) (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A)
include first mrk


theorem Display.single_split (r : SplitMove (tag₁ A) d p₀ f l₀ z) (mz : BoundedMarks top z) :
    PaidSingle op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) z := by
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
  have m₀ := (dv.rows.2.1 _ (dv.rows.1 _ first.1)).1
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,first.rep s lg reds₀ (lg.original s m₀) (.inr rfl)
    dv.raw.tree.ord (fun ⦃_ _ _⦄ l p => ((div₀.rep s l).ordinary dv.raw raw p).mp),k,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr view,vis,.inl ⟨_,_,_,fun t => lock' t.2,ex',
      _,_,_,_,_,_,_,rfl,(packed_iff s).mpr sm,ed',wd',marks⟩⟩⟩
end

variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs
variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b) (first : AllRed d l₀ reds)
    (mrk : MarkedBy d l₀ top) (at₀ : D v u) (cut : D x' x)
    (ne : u ≠ zero A) (nc : mem (zero A) c)
    (raw : Frame d' p₂ W₀ l₂) (mz : MarkedBy d' l₂ top)
include dv pos first mrk at₀ cut ne nc raw mz

theorem Burn.single_heat (red : mem x reds) :
    PaidSingle op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) (Diagram d' p₂ W₀ l₂) := by
  have vis := dv.visible s rs pos
  have tip' := dv.audience.bare s vis dv.raw at₀ hot.fire.1
  obtain ⟨_,nap,_⟩ := dv.staff _ red
  have after := dv.audience.active dv.raw at₀ hot.fire.2.1 red nap
  have chip : Kind l₁ v (solid A) ∧ SizeAt f' v bound ∧ Owned f' v x' bound := by
    rcases hot.fire.2.1.chip with t|t <;> exact (dv.payload.1 at₀ cut hot.fire.2.1 t).1 red
  have full : ∀ j, InPort j bound → Link f' j v x' := fun j u => (chip.2.2 _ _).mpr ⟨u,rfl⟩
  have one := (rs.ord s).1 _ rs.above _ ((first_le rs.coords.base pos).up rs.coords.cap rs.coords.start)
  have high₀ := (rs.ord s).1 _ rs.above _ (rs.coords.cap.1 _ rs.coords.start _ pos)
  have can : CanPay f' l₁ v bound := .inl (.inr ⟨chip.1,_,chip.2.1,high₀,.inr rfl⟩)
  have hit := full bound ⟨high₀,.inr rfl⟩
  obtain ⟨i₀,sz,positive⟩ := (dv.raw.points _ (hot.old hot.map.first)).positive
  have pl := SizeAt.place sz ⟨positive,.inr rfl⟩
  have home := dv.rows.1 _ red
  obtain ⟨z₀,co⟩ := dv.bill.1.coord home pl rs.coords.base (pl.ord dv.raw.words)
  obtain ⟨m₀,F,t',pr,small,ser,safe,ts,lst,absorb⟩ := dv.bill.red_seam_list s dv.raw dv.rows
    rs mrk hot.fire nap after red sz positive co hot.map.copies full
  obtain ⟨_,_,sz₁,l⟩ := hot.fire.2.2.1
  obtain rfl := sz.unique dv.raw.words sz₁
  have data₀ : ScaleData F op b d f l₀ homes reds tickets Θ₀ cap x r r m₀ i₀ z₀ :=
    ⟨home,sz,l,positive,co,small,ser,safe,fun h => (h red).elim,
      fun _ y t w v i z j u q => ((absorb y t w v i z).2.2 j u q).2⟩
  obtain ⟨e',g',h',b',p₃,W₁,l₃,sm,ed',wd',lab',view⟩ :=
    vis.pay s rs.frozen.closed rs.frozen.numbers hit lst
  have sh : OrdinaryCopy e p₁ f' l₁ v x' bound c t' b' g' h' e' p₃ W₁ l₃ :=
    ⟨⟨vis,tip',vis.targets.target hit,vis.path _ _ _ hit,sm,ed',.inr (.inl ⟨_,wd'⟩),lab',view⟩,
      hit,lst,wd'⟩
  obtain ⟨_,reds₀⟩ := replicate_set s hot.map reds
  obtain ⟨_,homes₀⟩ := replicate_set s hot.map homes
  obtain ⟨_,tab⟩ := hot.ledger s ser.code reds r m₀ tickets Θ₀ cap
  have k := hot.red_display s tab homes₀ reds₀ raw sh dv cut at₀ red ts data₀ rs
    pos pr (rs.lift_marks s mrk) (rs.lift_marks s mz)
  have z₀ := (at_zero hot.map.ord).resolve_left (Ne.symm ne)
  have lock' : ¬(tag₁ A = tag₁ A ∧ x' = zero A ∧ bound = tag₁ A) :=
    fun t => SetTree.irrefl _ (t.2.2 ▸ one)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,first.rep s hot.map reds₀ (hot.map.original s z₀) (.inl hot.fire.1.1.1)
    dv.raw.tree.ord (fun ⦃_ _ _⦄ _ p => (hot.ord_copy s p).mp),k,
    RunMove.unpack.mpr ⟨Framed.unpack.mpr view,vis,.inr ⟨_,tip',
      fun h => ne ((dv.audience.is_zero vis dv.raw at₀).mp h.2),
      .inl (.inr (.inl ⟨_,_,_,_,can,hit,lock',nc,lst,
        _,_,_,_,_,lst,(packed_iff s).mpr sm,_,_,_,rfl,ed',wd',lab'⟩))⟩⟩⟩

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
