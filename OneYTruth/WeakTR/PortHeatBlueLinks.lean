import OneYTruth.WeakTR.PortHeatBlueRoot

/-! The entire visible word table and the raised raw diagram have matching real edges. -/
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
variable (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂) (new : TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap)
    (sh : Burn e p₁ f' l₁ v x' r' c b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u) (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (plan : Planned F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀)
include dv nr
include bank₀ next₀ hs₀ new plan tgt pivot

include sh cut last₀
theorem Burn.blue_links : RowLinks (Twin D g' g) b homes' tickets' W₀ l₂ W₁ := by
  rintro w' w j z' ⟨k,y',y,q,p,t⟩ ord
  have sp := dv.audience.spine
  have win := sp.block sh.src.tree.ord cut last₀
  have raw := hot.map.origin s p
  have vis := sh.map.origin s q
  have o := (hot.ord_copy s raw).mp ord
  by_cases eq : y = x
  case neg =>
    exact hot.blue_tile s tab hs₀ tgt new sh dv cut last₀ nr pivot bank₀ next₀ plan p q o t eq
  subst y
  obtain rfl := sp.inj sh.src.tree.ord t cut
  rcases at_zero (hot.count raw) with rfl|nk
  case inr =>
    exact hot.blue_seam s tab hs₀ tgt new sh dv cut last₀ nr pivot bank₀ next₀ plan raw vis nk
  have below {i y} (edge : Link f i x y) : mem i r :=
    ((height_place hot.fire.2.2.1 hot.src.words).mp (link_place edge)).2
  rw [sh.first_mirror s vis]
  constructor
  · rintro ⟨_,l,u'⟩
    obtain ⟨i,z,a,b,u₀⟩ := (dv.links t o).mp l
    have h := hot.map.original s (hot.earlier raw (.edge a))
    have e := (hot.first_mirror s raw _ _).mpr ⟨_,a,h⟩
    exact ⟨_,_,e,(hot.plain_position s tab dv.rows dv.bill hs₀ bank₀ raw
      (link_place e) (.inr (below a))).mpr b,Twin.copy s sh.map hot.map win u₀ u' h⟩
  rintro ⟨_,_,edge,pos,c⟩
  obtain ⟨_,a,h⟩ := (hot.first_mirror s raw _ _).mp edge
  have g := hot.earlier raw (.edge a)
  obtain ⟨_,r₁⟩ := dv.audience.ordinary dv.raw (hot.old g) (dv.raw.targets.target a)
  have b := (hot.plain_position s tab dv.rows dv.bill hs₀ bank₀ raw
    (link_place edge) (.inr (below a))).mp pos
  exact ⟨_,(dv.links t o).mpr ⟨_,_,a,b,r₁⟩,
    Twin.reverse s sh.map hot.map win r₁ h c ((sp.lt r₁ last₀).mpr g)⟩

#print axioms Burn.blue_links

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
