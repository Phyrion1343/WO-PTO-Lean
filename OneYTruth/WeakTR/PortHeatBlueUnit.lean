import OneYTruth.WeakTR.PortHeatBlueFire

/-! Blue high intervals are singletons on both sides of the move, even when the arity is a limit. -/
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

include bank₀ next₀
omit hot tab dv nr in
theorem Booked.one_position (src : Frame d p₀ f l₀)
    (book : Booked op b f homes tickets Θ₀ cap) (hy : mem y homes)
    (pl : HasPlace f i y) (hi : mem b i) (price : ∀ m v, Tick tickets y i m v → m = zero A)
    (p : Position b homes tickets y i j) : Coord b tickets y i j := by
  rcases (Position.local_iff hy).mp p with ⟨l,_⟩|⟨_,k,t,w,l,a,⟨q,_⟩|⟨_,m,s₀⟩,ll,u⟩
  · exact (opposite bank₀.base l hi).elim
  · exact (opposite bank₀.base q hi).elim
  obtain rfl := price _ _ s₀
  obtain ⟨n,_,⟨_,v₀,e,t',r⟩,_⟩ := book.entry hy hi pl s₀
  obtain rfl := before_eq l e
  have h := (bank₀.rule _ (bank₀.ord.1 _ next₀.1 _ n) _ _).mp r
  have t₀ := h.unit (member_ord h.1 h.2.1)
  have eq : t = v₀ := by
    rcases at_zero (member_ord (pl.ord src.words) l.1) with rfl|nk
    · exact (a.low bank₀.base (at_zero bank₀.base).symm).trans
        (t'.low bank₀.base (at_zero bank₀.base).symm).symm
    exact book.single hy (pl.earlier src.words (.inl l.1) nk) bank₀.base a t'
  subst t
  obtain rfl := u.resolve_left (fun v => opposite (member_ord h.1 h.2.1) (t₀.2 _ v) ll)
  exact .inr ⟨hi,_,s₀⟩

omit tab bank₀ next₀ in
theorem Burn.zero_old (p : Image h k y w) (cy : Cone f l₀ r x y) (hy : mem y homes)
    (l : Le r i) (pl : HasPlace f i y) (t : Tick tickets y i m z) : m = zero A := by
  have hx := (dv.rows.at_heat s dv.raw (hot.member p) cy hot.fire.2.2.1).mp hy
  obtain ⟨_,q,a⟩ := (dv.rows.blue_cone s dv.raw ⟨hx,nr⟩ hot.fire.2.2.1 (hot.member p) cy).2 _ l pl
  have hi := l.down (pl.ord dv.raw.words) (hot.pivot_high s dv.rows p hy cy)
  exact (dv.bill.2.1 _ _ _ _ _ hy hi pl t q).1 a.2

omit bank₀ next₀ in
include plan in
theorem Burn.zero_new (p : Image h k y w) (cy : Cone f l₀ r x y) (hy : mem y homes)
    (l : Le r j) (pl : HasPlace W₀ j w) (t : Tick tickets' w j m z) : m = zero A := by
  rcases hot.classify s p (pl.ord hot.tab.words) with ⟨_,a⟩|⟨_,a⟩
  · obtain ⟨_,_,rfl,_⟩ := (hot.fresh s tab p pl cy a).mp t
    obtain ⟨_,_,d⟩ := plan ((dv.rows.at_heat s dv.raw (hot.member p) cy hot.fire.2.2.1).mp hy)
    exact (d.blue nr).1
  obtain ⟨_,_,_,tick,_⟩ := (hot.retained s tab p pl a).mp t
  have old := (hot.keep_place s p cy.1 a).mp pl
  refine hot.zero_old s dv nr p cy hy ?_ old tick
  rcases SetTree.Build.compare _ _ (old.ord dv.raw.words) hot.ord with low|u
  · obtain rfl := a.route.low hot.ord low
    exact (SetTree.irrefl _ (l.up hot.ord low)).elim
  exact u.symm.imp id Eq.symm

#print axioms Burn.zero_new

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
