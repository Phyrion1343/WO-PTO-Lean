import OneYTruth.WeakTR.PortHeatRedTile

/-! The split at F(k) leaves only padding above it. All lower positions point to the preceding visible root. -/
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

variable (tab : Reticket F f l₀ r x h reds r' m₀ tickets W₀ tickets' Θ₀ cap)
include tab
variable {t' : Obj A}
variable (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂) (book : Booked op b W₀ homes' tickets' Θ₀ cap)
    (sh : OrdinaryCopy e p₁ f' l₁ v x' bound c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (red : mem x reds) (ts : Times F c t')
    (data₀ : ScaleData F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀ i₀ z₀)
    (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include sh dv

include cut last₀ red ts data₀ rs
omit tab last₀ ts rs s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Display.red_halt (i : Obj A) (l : mem z₀ i) : Halt f' i x' := by
  rintro w ⟨h,t,d⟩
  obtain ⟨_,v⟩ := dv.raw.word (dv.rows.2.1 _ data₀.home).1
  have sz := (dv.sizes cut hot.fire.root.1).1 red
  have lim := (HasPlace.link (show Link f' i x' w from ⟨_,t,d⟩) sh.src.words sz.2).2
  have star₀ := (dv.letters cut hot.fire.root.1 t v).2.1 red _ _ data₀.size data₀.last i ⟨l,lim⟩
  obtain ⟨_,_,wd⟩ := sh.src.words.2 _ _ t
  exact (show Outside (star A) from .inr (.inl rfl)).ne _ (wd.unique star₀ d)

omit tab in
theorem Burn.red_visible_root (q : Image g' k x' w') (n : mem (zero A) k)
    (l : Register.Later k' k) (p : Image h' k' x' z') (t : lookup t' k m) :
    Owned W₁ w' z' m := by
  have tm := ((ts _ _).mp t).2
  have above := tm.above s rs.coords (rs.index_lt s data₀.small) data₀.ser
  have size := (sh.lst.at_index t).2.1
  have full : Owned f' v x' bound := by
    rcases hot.fire.2.1.chip with a|a <;>
      exact ((dv.payload.1 last₀ cut hot.fire.2.1 a).1 red).2.2
  intro i w
  rw [sh.split s q n l t]
  constructor
  · rintro (⟨a,_,e,j⟩|⟨a,e⟩)
    · obtain ⟨o,rfl⟩ := (full _ _).mp e
      exact ⟨⟨o.1,a⟩,sh.map.single _ j p⟩
    exact (dv.red_halt hot sh cut red data₀ i
      (above.up (e.pos sh.src.words).2 a) _ e).elim
  rintro ⟨⟨a,h⟩,rfl⟩
  exact .inl ⟨h,_,(full _ _).mpr ⟨⟨a,.inl (Le.up h (rs.ord s) size)⟩,rfl⟩,p⟩

#print axioms Burn.red_visible_root

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
