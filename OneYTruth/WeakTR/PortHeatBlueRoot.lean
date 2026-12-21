import OneYTruth.WeakTR.PortHeatBlueTile

/-! Root lengths and bottom addresses along a blue or foreign seam. -/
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

include bank₀ next₀ hs₀ plan pivot
theorem Burn.blue_end (p : Image h k x w) (l : Register.Later k' k)
    (m : Plus r k' i) (m' : Plus r' k' j) (q : Image h k' x w') :
    Endpoint b homes' tickets' w i j := by
  by_cases hx : mem x homes
  · obtain ⟨_,_,cfg⟩ := plan hx
    have fin := ((hot.map.eq _ _ _).mp p).1.up (omega_ord _) hot.map.copies
    obtain ⟨_,t,_⟩ := Time.total F fin
    have n := (omega_ord _).1 _ fin _ l.1
    have e := (cfg.unit_rise s bank₀ next₀ nr n l t).unique s
      (member_ord (hot.count p) l.1) m'
    exact .inl ⟨(hs₀.at_image s hot.map p).mpr hx,
      e ▸ (hot.root_end s tab dv.rows cfg p l t m q).2.2⟩
  obtain rfl := pivot.away hx hot.ord
  exact .inr ⟨fun t => hx ((hs₀.at_image s hot.map p).mp t),
    m'.unique s (member_ord (hot.count p) l.1) m⟩

include sh cut last₀ tgt new
theorem Burn.blue_seam (p : Image h k x w) (q : Image h' k x' w') (nk : mem (zero A) k) :
    Link W₁ j w' z' ↔ ∃ i z, Link W₀ i w z ∧ Position b homes' tickets' w i j ∧
      Twin D g' g z' z := by
  have win := dv.audience.spine.block sh.src.tree.ord cut last₀
  have n := ((hot.map.eq _ _ _).mp p).1
  obtain ⟨k',l⟩ := precedes (n.up (omega_ord _) hot.map.copies) nk
  have le : Le k' c := .inl (n.down hot.map.count l.1)
  obtain ⟨_,m⟩ := plus s hot.ord (le.ord hot.map.count)
  obtain ⟨_,m'⟩ := plus s sh.ord (le.ord hot.map.count)
  obtain ⟨_,a⟩ := hot.map.full le hot.map.first
  obtain ⟨_,b₀⟩ := sh.map.full le sh.map.first
  have cp := Twin.copy s sh.map hot.map win cut b₀ a
  obtain ⟨sz,own⟩ := hot.head s p l a m
  have end₀ := hot.blue_end s tab hs₀ dv nr pivot bank₀ next₀ plan p l m m' a
  rw [(sh.head s q l b₀ m').2]
  constructor
  · rintro ⟨t,rfl⟩
    rcases end₀ with ⟨hy,co⟩|⟨n,rfl⟩
    · obtain ⟨_,r,f⟩ := new.1.cover s tgt bank₀ next₀ hy sz co t
      exact ⟨_,_,(own _ _).mpr ⟨r,rfl⟩,.inl ⟨hy,f⟩,cp⟩
    exact ⟨_,_,(own _ _).mpr ⟨t,rfl⟩,.inr ⟨n,rfl⟩,cp⟩
  rintro ⟨_,_,edge,pos,r₀⟩
  obtain ⟨t,rfl⟩ := (own _ _).mp edge
  refine ⟨?_,sh.map.single _ (Twin.reverse s sh.map hot.map win cut a r₀ sh.map.first) b₀⟩
  rcases end₀ with ⟨hy,co⟩|⟨n,rfl⟩
  · exact pos.limits s tgt new bank₀ next₀ (link_place edge) hy sz co
  exact ((Position.away n).mp pos).symm ▸ t

#print axioms Burn.blue_seam

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
