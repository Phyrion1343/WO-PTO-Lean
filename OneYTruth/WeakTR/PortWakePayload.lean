import OneYTruth.WeakTR.PortWakeParts

/-! Actual activation preserves every chip, including those of older red owners. -/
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


variable (wk : Woken k₀ d p₀ f l₀ u h bound e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

variable (raw : Frame d₀ p₃ W₂ l₃) (nap : Rest d₀ p₃ W₂ l₃ x k₀ z)
    (sc : SumScale x (slot A (length k₀)) g' d₀)
include raw nap sc

variable (dv : Display op cost k₀ D b bound Θ₀ cap d₀ p₃ W₂ l₃ homes reds tickets d p₀ f l₀)
    (at₀ : D u x) (red : mem x reds) (last₀ : Register.Later z d₀)
    (chg : Awaken reds x reds') (sz : SizeAt W₂ x a) (co : Coord b tickets x a e)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
omit raw
include dv at₀

include red last₀ chg
variable (tip : Register.Later u d)
include tip

theorem Woken.payload : Payload (AppendMap D u g g') bound reds' p₃ l₃ f' l₂ := by
  have sp := wk.spine s dv.raw nap sc dv.audience.spine at₀
  have frm := wk.frame s tip
  have rep := wk.old_part s
  have ord : Ordinary l₃ x := .inl (dv.rows.2.1 _ (dv.rows.1 _ red)).2.1.1
  constructor
  · intro i v j y k t r l h₀
    have n := (sp.ends t).2
    have m := Belongs.before dv.raw.tree n l
    rcases t with ⟨p,q⟩|⟨_,p,q⟩
    · have vx := (dv.audience.spine.lt q at₀).mp p
      have yx := (member_ord dv.raw.tree.ord (dv.audience.spine.ends at₀).2).1 _ vx _ m
      obtain ⟨b₀,r₀⟩ := Woken.earlier s sc r yx
      have keep : Stay u i i := ⟨p,rfl⟩
      have own : Stay u j j := ⟨b₀,rfl⟩
      obtain ⟨hot,cold⟩ := dv.payload.1 q r₀ l h₀
      constructor
      · intro a₀
        obtain ⟨k₀,s₀,z₀⟩ := hot ((chg _).mp a₀).1
        exact ⟨rep.kind keep k₀,rep.size keep s₀,rep.owned keep own z₀⟩
      intro a₀
      obtain ⟨k₀,_,⟨o,_,w,t⟩,s₀,z₀⟩ := cold
        (fun h => a₀ ((chg _).mpr ⟨h,fun e => SetTree.irrefl _ (e ▸ yx)⟩))
      exact ⟨rep.kind keep k₀,_,⟨o,_,rep.size own w,t⟩,rep.size keep s₀,rep.owned keep own z₀⟩
    obtain ⟨v₀,kt,_,w,wh⟩ :=
      wk.cargo s nap sc dv last₀ p q (Ordinary.off_chip dv.raw.data.single ord l.chip)
    obtain ⟨_,b₀⟩ := (dv.raw.full.2 _ n).exists
    have rr := (Frame.cargo dv.raw b₀ (nap.2 _ _ v₀ b₀) l.chip).1
    have ey := Belongs.unique dv.raw.tree.single dv.raw.data.single rr l
    subst y
    have ej := wk.origin s nap sc dv at₀ r; subst j
    have ht : Chip l₂ i := l.chip.imp (kt _) (kt _)
    exact ⟨fun a => (((chg _).mp a).2 rfl).elim,fun _ => ⟨kt _ h₀,(Frame.cargo frm w wh ht).2⟩⟩
  intro i v j y t r l h₀
  have n := (sp.ends t).2
  have m := ViaT.before dv.raw.tree n l
  rcases t with ⟨p,q⟩|⟨_,p,q⟩
  · have vx := (dv.audience.spine.lt q at₀).mp p
    have yx := (member_ord dv.raw.tree.ord (dv.audience.spine.ends at₀).2).1 _ vx _ m
    obtain ⟨b₀,r₀⟩ := Woken.earlier s sc r yx
    have keep : Stay u i i := ⟨p,rfl⟩
    obtain ⟨k₀,s₀,z₀⟩ := dv.payload.2 q r₀ l h₀
    exact ⟨rep.kind keep k₀,rep.size keep s₀,rep.owned keep (show Stay u j j from ⟨b₀,rfl⟩) z₀⟩
  obtain ⟨v₀,kt,_,w,wh⟩ :=
    wk.cargo s nap sc dv last₀ p q (Ordinary.off_exit dv.raw.data.single ord h₀)
  obtain ⟨_,b₀⟩ := (dv.raw.full.2 _ n).exists
  have rr := (Frame.cargoT dv.raw b₀ (nap.2 _ _ v₀ b₀) h₀).1
  have ey := ViaT.unique dv.raw.tree.single rr l
  subst y
  have ej := wk.origin s nap sc dv at₀ r; subst j
  exact ⟨kt _ h₀,(Frame.cargoT frm w wh (kt _ h₀)).2⟩

#print axioms Woken.payload

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
