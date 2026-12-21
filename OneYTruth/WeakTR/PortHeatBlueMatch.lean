import OneYTruth.WeakTR.PortHeatPaired

/-! Equivalence of the raw and visible position tests under paired slides in the blue cone. -/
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

include bank₀ next₀ hs₀ new plan tgt
theorem Burn.paired_high (p : Image h k y w) (cy : Cone f l₀ r x y)
    (hy : mem y homes) (l : Le r i) (old : HasPlace f i y)
    (pl : HasPlace W₀ j w) (a : Paired r r' k i j t v') (pos : Position b homes tickets y i t) :
    Position b homes' tickets' w j v' := by
  have hv := (hs₀.at_image s hot.map p).mpr hy
  have hi := l.down (old.ord dv.raw.words) (hot.pivot_high s dv.rows p hy cy)
  have hj := (hot.above s dv.rows p hy (.inl ⟨cy,a.slides.1⟩)).mpr hi
  have u := dv.bill.1.one_position s bank₀ next₀ dv.raw hy old hi
    (fun _ _ t => hot.zero_old s dv nr p cy hy l old t) pos
  obtain ⟨_,co⟩ := new.1.coord hv pl bank₀.base (pl.ord tgt.words)
  refine .inl ⟨hv,new.1.at_end bank₀ next₀ hv pl ?_⟩
  rcases a with ⟨raw,vis⟩|⟨rfl,rfl,k',nk,h₀,h₁⟩
  · have adj := hot.adjust_coord s tab dv.rows dv.bill bank₀ p hy (.inl ⟨cy,raw⟩) pl u co
    have eq := adj.single s (hot.count p) (old.ord dv.raw.words) (.inl ⟨cy,l,nr,vis⟩)
    exact eq ▸ co
  obtain ⟨_,_,cfg⟩ := plan ((dv.rows.at_heat s dv.raw (hot.member p) cy hot.fire.2.2.1).mp hy)
  have fin := ((hot.map.eq _ _ _).mp p).1.up (omega_ord _) hot.map.copies
  have n := (omega_ord _).1 _ fin _ nk
  obtain ⟨_,e,a⟩ := Register.next_index n
  obtain ⟨_,t₀,_⟩ := Time.total F a
  have eq := (cfg.unit_rise s bank₀ next₀ nr n e t₀).unique s (member_ord (hot.count p) nk) h₁
  subst v'
  exact .inr ⟨hj,_,(hot.fresh s tab p pl cy ⟨_,nk,h₀⟩).mpr
    ⟨cfg.small,cfg.paid t₀,rfl,_,_,nk,h₀,e,t₀⟩⟩

include pivot
theorem Burn.paired_push (p : Image h k y w) (cy : Cone f l₀ r x y)
    (old : HasPlace f i y) (pl : HasPlace W₀ j w) (a : Paired r r' k i j t v')
    (pos : Position b homes tickets y i t) : Position b homes' tickets' w j v' := by
  rcases SetTree.Build.compare _ _ (old.ord dv.raw.words) hot.ord with l|l
  · have u := a.slides.1.below hot.ord l
    have m := (dv.prefix_row s hot.fire pivot bank₀ next₀ (hot.member p) cy old pos).mpr l
    have z := a.slides.2.below pivot.ord m
    subst j v'
    exact (hot.plain_position s tab dv.rows dv.bill hs₀ bank₀ p pl (.inr l)).mpr pos
  by_cases hy : mem y homes
  · exact hot.paired_high s tab hs₀ tgt new dv nr bank₀ next₀ plan p cy hy
      (l.symm.imp id Eq.symm) old pl a pos
  have hx := fun m => hy ((dv.rows.at_heat s dv.raw (hot.member p) cy hot.fire.2.2.1).mpr m)
  obtain rfl := pivot.away hx hot.ord
  have e := (Position.away hy).mp pos
  subst t
  refine .inr ⟨fun m => hy ((hs₀.at_image s hot.map p).mp m),?_⟩
  rcases a with ⟨u,v⟩|⟨_,_,_,lt,u,v⟩
  · exact ShiftRow.single s (hot.count p) v u
  exact v.unique s (member_ord (hot.count p) lt) u

#print axioms Burn.paired_push

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
