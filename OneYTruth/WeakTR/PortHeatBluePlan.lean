import OneYTruth.WeakTR.PortHeatBlueDisplay

/-! A zero ticket at the blue pivot uses the unit series. -/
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

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs
variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (pos : mem (zero A) b) (first : mem (zero A) reds)
    (mrk : MarkedBy d l₀ top) (at₀ : D v u) (cut : D x' x)
    (ne : u ≠ zero A) (nc : mem (zero A) c)
    (raw : Frame d' p₂ W₀ l₂) (mz : MarkedBy d' l₂ top)

include dv
omit hot in
theorem Display.blue_plan (nr : ¬mem x reds) (pivot : Pivot b homes tickets f x r r' i₀ z₀) :
    ∃ F, Indexed F ∧ Planned F op b d f l₀ homes reds tickets Θ₀ cap x r r' (zero A) := by
  have small := rs.weights.start
  by_cases hx : mem x homes
  · have co := (Endpoint.local_iff hx).mp pivot.coord
    have pl := SizeAt.place pivot.size ⟨pivot.pos,.inr rfl⟩
    have inside := dv.bill.1.boundary rs.coords hx pl co
    obtain ⟨F,ser,safe,_⟩ := rs.coords.segment s (rs.index_lt s small) inside
    exact ⟨F,ser.code,fun _ => ⟨_,_,hx,pivot.size,pivot.old,pivot.pos,co,small,ser,safe,
      fun _ => ⟨rfl,pivot.step,pivot.ord⟩,fun red => (nr red).elim⟩⟩
  obtain ⟨F,ser,_,_⟩ := rs.coords.segment s (rs.index_lt s small) rs.coords.start
  exact ⟨F,ser.code,fun h => (hx h).elim⟩

omit rs hot dv in
theorem visible_burn (frm : Frame e p₁ f' l₁) (fire : Firing e p₁ f' l₁ v x' r')
    (count : mem c (omega A)) :
    ∃ e' g' h' b' p₃ W₁ l₃, Burn e p₁ f' l₁ v x' r' c b' g' h' e' p₃ W₁ l₃ := by
  obtain ⟨_,n,cl⟩ := SetTree.closed (pair (omega A) l₁)
  obtain ⟨nums,m⟩ := parts cl n
  have u := fire.1.1.1
  obtain ⟨_,_,_,b⟩ := layout s ((omega_ord _).1 _ frm.size _ u) count
    (frm.prior _ _ _ (fire.payment frm)).2
  obtain ⟨_,r₀⟩ := b.addresses s
  obtain ⟨_,p,_⟩ := tree_graph s frm.tree.low r₀ cl nums
  obtain ⟨_,l,_⟩ := data_graph s r₀ (frm.data.restrict frm.tree.ord u) cl nums m
  obtain ⟨_,w⟩ := fire.graph s frm r₀
  exact ⟨_,_,_,_,_,_,_,frm,fire,r₀,p,w,l,w.tables s frm fire r₀ p l⟩
#print axioms visible_burn

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
