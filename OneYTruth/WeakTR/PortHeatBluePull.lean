import OneYTruth.WeakTR.PortHeatBlueMatch

/-! Lifting a new position back to an old row, and recovering the precise old row at the pivot. -/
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

theorem Burn.paired_pull (p : Image h k y w) (cy : Cone f l₀ r x y)
    (old : HasPlace f i y) (pl : HasPlace W₀ j w) (q : Slide r k i j)
    (pos : Position b homes' tickets' w j v') :
    ∃ t, Position b homes tickets y i t ∧ Slide r' k t v' := by
  rcases SetTree.Build.compare _ _ (old.ord dv.raw.words) hot.ord with l|l
  · have u := q.below hot.ord l
    subst j
    have a := (hot.plain_position s tab dv.rows dv.bill hs₀ bank₀ p pl (.inr l)).mp pos
    exact ⟨_,a,.inl (.inl ⟨(dv.prefix_row s hot.fire pivot bank₀ next₀
      (hot.member p) cy old a).mpr l,rfl⟩)⟩
  by_cases hy : mem y homes
  case neg =>
    have hx := fun m => hy ((dv.rows.at_heat s dv.raw (hot.member p) cy hot.fire.2.2.1).mpr m)
    have e := (Position.away (fun t => hy ((hs₀.at_image s hot.map p).mp t))).mp pos
    subst v'
    obtain rfl := pivot.away hx hot.ord
    exact ⟨_,.inr ⟨hy,rfl⟩,q⟩
  have hv := (hs₀.at_image s hot.map p).mpr hy
  have hg : Le r i := l.symm.imp id Eq.symm
  have hj : Le r j := by
    rcases q with a|⟨_,_,_,t⟩
    · exact a.after hg
    exact t.le
  have bj := hj.down (pl.ord tgt.words) (hot.pivot_high s dv.rows p hy cy)
  have single := fun (z) (a : Position b homes' tickets' w j z) =>
    new.1.one_position s bank₀ next₀ tgt hv pl bj
      (fun _ _ m => hot.zero_new s tab dv nr plan p cy hy hj pl m) a
  obtain ⟨t₀,c⟩ := dv.bill.endpoint dv.raw bank₀ old
  have t := c.position dv.bill bank₀ next₀ old
  have eq : i = r → t₀ = r' := by
    intro e
    subst i
    have inter : Interior f l₀ r x y := ⟨cy,by
      rintro rfl
      exact SetTree.irrefl _ ((height_place hot.fire.2.2.1 hot.src.words).mp old).2⟩
    exact c.single dv.bill bank₀ (.inl old)
      (dv.base_endpoint s hot.fire nr pivot bank₀ next₀ (hot.member p) inter)
  have pr := Le.up (at_zero (member_ord pivot.ord pivot.step.1)).symm pivot.ord pivot.step.1
  obtain ⟨_,a⟩ := Paired.visible s pivot.ord (hot.count p) pr
    (c.ord dv.raw dv.bill bank₀ (.inl old)) eq q
  have b := hot.paired_push s tab hs₀ tgt new dv nr pivot bank₀ next₀ plan p cy old pl a t
  have same := new.1.single hv pl bank₀.base (single _ b) (single _ pos)
  exact ⟨_,t,same ▸ a.slides.2⟩

omit tab hs₀ new plan tgt in
theorem Burn.read_base (p : Image h k y w) (cy : Interior f l₀ r x y)
    (pl : HasPlace f i y) (pos : Position b homes tickets y i r') : i = r := by
  obtain ⟨_,e,_⟩ := cy.at_base s dv.raw (hot.member p)
  have q := dv.base_endpoint s hot.fire nr pivot bank₀ next₀ (hot.member p) cy
  exact position_unique s dv.bill bank₀ next₀ dv.raw pl (link_place e) pos
    (q.position dv.bill bank₀ next₀ (link_place e))

#print axioms Burn.paired_pull

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
