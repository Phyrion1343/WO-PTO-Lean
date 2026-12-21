import OneYTruth.WeakTR.PortHeatChip

/-! Chip and exit ownership after a blue heat. -/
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

variable (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂) (new : TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap)
    (sh : Burn e p₁ f' l₁ v x' r' c b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u) (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (plan : Planned F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀)
include dv rs₀ sh cut last₀ tgt

theorem Burn.blue_payload : Payload (Twin D g' g) bound reds' p₂ l₂ W₁ l₃ := by
  have cp := hot.block tgt
  have sp := dv.audience.spine
  have win := sp.block sh.src.tree.ord cut last₀
  constructor
  · rintro i y j z r ⟨k,u₀,v₀,l,a,p⟩ t h₀ q
    have n := (sh.map.coordinates l).1
    have m := sh.map.origin s l
    obtain ⟨_,o,bel⟩ := cp.pull_chip s a h₀
    obtain ⟨_,b⟩ := dv.audience.ordinary dv.raw (cp.old (cp.map.coordinates o).2.1) (.inl bel.owner)
    have j₀ := Twin.reverse s sh.map cp.map win b (cp.map.origin s o) t ((sp.lt b last₀).mpr (cp.map.coordinates o).2.1)
    obtain ⟨active,cold⟩ := dv.payload.1 p b bel
      ((cp.kind s a).mp q)
    unfold ChipView
    rw [rs₀.at_image s cp.map (cp.map.origin s o)]
    constructor
    · intro r
      obtain ⟨q,w,r₀⟩ := active r
      have off : ¬Cone f' l₁ r' x' u₀ := fun cy =>
        tag₀₁ A (pair_split ((sh.fire.2.2.2.1 _ cy).1.unique sh.src.data.single q)).2
      have mir := sh.mirror s m (off_cone sh.src (.inr q) off) (by rintro rfl; exact off sh.fire.root)
      exact ⟨(kind_image s sh.map sh.lab m).mpr q,(sh.off_size s m (.inr q) off).mpr w,
        mir.owned (sh.map.single _) r₀ j₀⟩
    intro r
    obtain ⟨q,_,ht,w,z⟩ := cold r
    exact ⟨(kind_image s sh.map sh.lab m).mpr q,sh.chip s m j₀ (dv.read_owner p b bel r) ht w z⟩
  rintro i y j z ⟨k,u₀,v₀,l,a,p⟩ t h₀ q
  have n := (sh.map.coordinates l).1
  have m := sh.map.origin s l
  obtain ⟨_,o,bel⟩ := cp.pullT s a q h₀
  obtain ⟨_,b⟩ := dv.audience.ordinary dv.raw (cp.old (cp.map.coordinates o).2.1) (.inl bel.owner)
  have j₀ := Twin.reverse s sh.map cp.map win b (cp.map.origin s o) t ((sp.lt b last₀).mpr (cp.map.coordinates o).2.1)
  obtain ⟨q,w,r₀⟩ := dv.payload.2 p b bel
    ((cp.kind s a).mp q)
  have off := Warm.no_exit (x := x') (c := r') sh.src q
  have ne := sh.fire.root.1.off_exit sh.src.data.single q
  have mir := sh.mirror s m off ne
  exact ⟨(kind_image s sh.map sh.lab m).mpr q,(sh.cold_size s m off ne).mpr w,mir.owned (sh.map.single _) r₀ j₀⟩

#print axioms Burn.blue_payload

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
