import OneYTruth.WeakTR.PortInsertionDisplay

/-! Section 6.2. Issuing a qualified answer or a private answer costs one locked turn. -/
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

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b)
include dv pos

variable (first : mem (zero A) reds) (mrk : MarkedBy d l₀ top)
    (at₀ : D v u) (tip : Bare d p₀ l₀ u) (ne : u ≠ zero A)
include first at₀ tip ne

theorem Display.act_pay (q : AnswerAt J b p₀ f l₀ u z y) (out₀ : Framed z) :
    Follows op cost K k₀ b bound Θ₀ cap (Diagram e p₁ f' l₁) z := by
  obtain ⟨aw,h,j,m,p,_,read,pay,r,p₄,W₂,l₄,g,d',_,p₂,W₀,l₂,rfl,tmp,sc,p',rfl,ed,lab,wd⟩ := q
  obtain rfl := dv.raw.full.single p p'
  have vis := dv.visible s rs pos
  have t := dv.audience.bare s vis dv.raw at₀ tip
  obtain ⟨h',k⟩ := vis.word t.1.1
  obtain ⟨awake,guard,read',tender⟩ := dv.host_call s at₀ p k rs vis aw read pay
  obtain ⟨_,len,w⟩ := vis.words.2 _ _ k
  have lim : Le m len := .inl (Le.down (tender.position w).2 w.finish tender.bound)
  obtain ⟨_,_,_,_,_,g',e',_,p₃,W₁,l₃,eq,_,sc',k',rfl,ed',lab',wd'⟩ :=
    install s vis t.1.1 tmp rs.frozen.closed rs.frozen.numbers k w lim
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain rfl := vis.full.single k k'
  obtain ⟨_,_,raw⟩ := dv.raw.words.2 _ _ p
  have ins : Insertion d p₀ f l₀ u h m r p₄ W₂ l₄ g d' p₂ W₀ l₂ :=
    ⟨dv.raw,tip,p,tmp,scale_iff.mp sc,ed,lab,wd,_,raw,
      .inl (Le.down (pay.position raw).2 raw.finish pay.bound)⟩
  have sh : Insertion e p₁ f' l₁ v h' m r p₄ W₂ l₄ g' e' p₃ W₁ l₃ :=
    ⟨vis,t,k,tmp,scale_iff.mp sc',ed',lab',wd',_,w,lim⟩
  have avail : mem u homes → SizeAt f u b :=
    fun l => LocalAt.call p (dv.rows.2.1 _ l).2.1 pay
  obtain ⟨_,ch⟩ := within_columns s homes u
  obtain ⟨_,cr⟩ := within_columns s reds u
  have res := ins.display s (read.imp And.left And.left) cr sh dv at₀ ch
    (Framed.unpack.mp out₀) rs.coords.base avail
    (fun n => Le.down (read.position dv.raw (avail n)).2 rs.coords.base pay.bound)
  have h₀ := (at_zero (member_ord dv.raw.tree.ord tip.1.1)).resolve_left (Ne.symm ne)
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,(cr _).mpr ⟨first,h₀⟩,res,RunMove.unpack.mpr
    ⟨Framed.unpack.mpr (res.visible s rs pos),vis,.inr ⟨_,t,
      fun a => ne ((dv.audience.is_zero vis dv.raw at₀).mp a.2),
      .inr ⟨awake,_,_,_,_,k,guard,read',tender,sh.apply⟩⟩⟩⟩

#print axioms Display.act_pay

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
