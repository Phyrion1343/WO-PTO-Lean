import OneYTruth.WeakTR.PortHeatRedRoot

/-! Real-address correspondence in the shadow of a red heat move, on and off the seam. -/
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

include hs₀ tgt book cut last₀ red ts data₀ rs
theorem Burn.red_links (positive : mem (zero A) b) :
    RowLinks (Twin D g' g) b homes' tickets' W₀ l₂ W₁ := by
  rintro i y j z ⟨k,w,t,p,q,r₀⟩ ord
  have sp := dv.audience.spine
  have win := sp.block sh.src.tree.ord cut last₀
  have raw := hot.map.origin s q
  have original := (hot.ord_copy s raw).mp ord
  by_cases pl : k = zero A ∨ t ≠ x
  · exact hot.red_tile s tab hs₀ tgt book sh dv cut last₀ red rs positive q p original r₀ pl
  obtain rfl := Classical.byContradiction (fun ne : t ≠ x => pl (.inr ne))
  obtain rfl := sp.inj sh.src.tree.ord r₀ cut
  have n := (hot.map.coordinates q).1
  have nz := (at_zero (hot.count raw)).resolve_left (fun e => pl (.inl e.symm))
  obtain ⟨k',l⟩ := precedes (n.up (omega_ord _) hot.map.copies) nz
  have m : Le k' c := .inl (n.down hot.map.count l.1)
  obtain ⟨_,a₀⟩ := plus s hot.ord (m.ord hot.map.count)
  obtain ⟨_,u₀⟩ := hot.map.full m hot.map.first
  obtain ⟨_,u₁⟩ := sh.map.full m sh.map.first
  obtain ⟨_,ss⟩ := sh.lst.2.2.1 _ ⟨nz,n⟩
  obtain ⟨sz,own,end₀⟩ := hot.root_end s tab dv.rows data₀ raw l ((ts _ _).mp ss).2 a₀ u₀
  have hy := (hs₀.at_image s hot.map raw).mpr data₀.home
  have sh₀ := hot.red_visible_root s sh dv cut last₀ red ts data₀ rs p nz l u₁ ss
  rw [sh₀]
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨_,a,b⟩ := book.cover s tgt rs.coords rs.tickets hy sz end₀ h
    exact ⟨_,_,(own _ _).mpr ⟨a,rfl⟩,.inl ⟨hy,b⟩,Twin.copy s sh.map hot.map win cut u₁ u₀⟩
  rintro ⟨_,_,a,b,t⟩
  obtain ⟨_,rfl⟩ := (own _ _).mp a
  have r := Twin.reverse s sh.map hot.map win cut u₀ t sh.map.first
  have l := ((Position.local_iff hy).mp b)
  have pl := link_place a
  obtain ⟨_,c⟩ := book.coord hy pl rs.coords.base (pl.ord tgt.words)
  have em := book.embedding s tgt rs.coords rs.tickets hy sz end₀
  have m := (pl.span tgt.words sz).2
  exact ⟨⟨l.pos s tgt book rs.coords rs.tickets hy pl,
    (l.upper book rs.coords hy pl c).chain (em.bound m ⟨m,c⟩) em.finish⟩,
    sh.map.single _ r u₁⟩

#print axioms Burn.red_links

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
