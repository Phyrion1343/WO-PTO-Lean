import OneYTruth.WeakTR.PortHeatBlueBorder

/-! The visible cone equals the image of the real cone. A solid red chip cannot contribute a spurious edge into a nonred cone. -/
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

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (fire : Firing d p₀ f l₀ u x r) (cut : D x' x) (last₀ : D v u)
    (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
include dv fire nr

omit fire nr s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Display.into_clean (p : D y' y) (q : D z' z) (o : Ordinary l₁ y')
    (e : Link f' j y' z') (clean : ¬mem z reds) : Ordinary l₀ y := by
  rcases dv.raw.points _ (dv.audience.spine.ends p).2 with ⟨h,_⟩|⟨h,_⟩|⟨x,_,h,_⟩|h
  · exact .inl h
  · exact .inr h
  · have m := Belongs.before dv.raw.tree (dv.audience.spine.ends p).2 h
    obtain ⟨_,a⟩ := dv.audience.ordinary dv.raw
      (dv.raw.tree.ord.1 _ (dv.audience.spine.ends p).2 _ m) (.inl h.owner)
    obtain ⟨_,l⟩ : ∃ k, Kind l₀ y k := by
      rcases h.chip with t|t <;> exact ⟨_,t⟩
    obtain ⟨red,cold⟩ := dv.payload.1 p a h l
    by_cases n : mem x reds
    · obtain ⟨_,rfl⟩ := ((red n).2.2 _ _).mp e
      obtain rfl := dv.audience.spine.single a q
      exact (clean n).elim
    have chip : Chip l₁ y' := by
      rcases h.chip with t|t
      · exact .inl ((dv.payload.1 p a h t).2 n).1
      exact .inr ((dv.payload.1 p a h t).2 n).1
    exact (o.off_chip dv.tables.data.single chip rfl).elim
  obtain ⟨_,t,_⟩ := h.2.2.2.2
  obtain ⟨i,b,g₀,c⟩ := t
  have ni := dv.raw.tree.inside _ _ (dv.audience.spine.ends p).2 b
  have l := Belongs.before dv.raw.tree ni (.inr ⟨g₀,c⟩)
  obtain ⟨_,a⟩ := dv.audience.ordinary dv.raw (dv.raw.tree.ord.1 _ ni _ l)
    (.inl (ViaT.owner (show ViaT (lookup p₀) l₀ y _ from ⟨_,b,g₀,c⟩)))
  exact (o.off_exit dv.tables.data.single
    (dv.payload.2 p a ⟨_,b,g₀,c⟩ h.1).1 rfl).elim

include cut pivot bank₀ next₀

theorem Display.image_cone (p : D y' y) (cy : Cone f l₀ r x y) : Cone f' l₁ r' x' y' := by
  have n := (dv.audience.spine.ends p).2
  refine ⟨.inl (dv.sizes.normal p (fire.2.2.2.1 _ cy).1 (dv.cone_clean s fire nr n cy)),?_⟩
  by_cases eq : y = x
  · subst y
    obtain rfl := dv.audience.spine.inj dv.tables.tree.ord p cut
    exact .refl _ _
  have inter : Interior f l₀ r x y := ⟨cy,eq⟩
  obtain ⟨_,l,_⟩ := inter.at_base s dv.raw n
  have a := dv.base_endpoint s fire nr pivot bank₀ next₀ n inter
  exact dv.links.trace s dv.raw dv.rows dv.bill dv.tables dv.audience bank₀.base p cut cy.1
    (a.position dv.bill bank₀ next₀ (link_place l)) (link_place l) cy.2

theorem Display.exact_cone (vis : Frame e p₁ f' l₁) (p : D y' y) :
    Cone f' l₁ r' x' y' ↔ Cone f l₀ r x y := by
  let P i := ∀ y, D i y → Cone f' l₁ r' x' i → Cone f l₀ r x y
  have low : Wide P := by
    intro X Γ i z
    refine allObj s ?_
    intro Y Δ π l y q
    have b := z.comp (l.ground B)
    exact (dv.audience.spine.low b q).imp ((cone_def s (.const _ _) (.const _ _)
      (.const _ _) (.const _ _) b).imp
      (cone_def s (.const _ _) (.const _ _) (.const _ _) (.const _ _) q))
  have all : ∀ i, P i := by
    refine Wide.induct s (P:=P) low ?_
    intro i ih y t cy
    have n := (dv.audience.spine.ends t).1
    rcases cy.2.first s (vis.inside r') n (link_low s _ _) with eq|⟨j,edge,tail⟩
    · subst i
      obtain rfl := dv.audience.spine.single t cut
      exact fire.root
    obtain ⟨_,q⟩ := dv.audience.spine.all j (vis.inside _ _ _ n edge)
    have z := ih _ (vis.prior _ _ _ edge).2 _ q ⟨vis.targets.target edge,tail⟩
    have ord := dv.into_clean t q cy.1 edge
      (dv.cone_clean s fire nr (dv.audience.spine.ends q).2 z)
    obtain ⟨_,_,e,h,a⟩ := (dv.links t ord).mp edge
    obtain rfl := dv.audience.spine.single a q
    exact (dv.no_entry s fire pivot bank₀ next₀ ord e z h (.inr rfl)).2
  exact ⟨all _ _ p,dv.image_cone s fire cut nr pivot bank₀ next₀ p⟩

#print axioms Display.exact_cone

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
