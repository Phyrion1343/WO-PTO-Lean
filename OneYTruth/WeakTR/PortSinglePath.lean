import OneYTruth.WeakTR.PortSingleEdges

/-! Physical ancestry on the bottom and on each repeated or shifted positive row. -/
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
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.path_iff (low : WRel D) (a : D x x') (b : D i y)
    (n : Level s₀ r) (o : IsOrd r) (r₀ : mem s₀ (omega A)) :
    Trace (Link f r) i x ↔ OnPath M ι₀ s₀ x' y := by
  let P (i : Obj A) := ∀ y, D i y → (Trace (Link f r) i x ↔ OnPath M ι₀ s₀ x' y)
  have pd : Wide P := by
    intro X Γ p i₀
    refine allObj s ?_
    intro Y Δ π h v t
    let k := i₀.comp (h.ground B)
    exact (low k t).imp ((trace_link_def s (.const _ _) (.const _ _) k (.const _ _)).iff
      (path_low s M ι₀ (.const _ _) (.const _ _) t))
  refine Wide.induct s (P:=P) pd ?_ i y b
  intro j ih z q
  have l := mt₀.ends q
  constructor
  · intro t
    rcases t.first s (mt₀.frm.inside r) l.1 (link_low s _ _) with e|⟨_,e,w⟩
    · subst j
      obtain rfl := mt₀.single a q
      obtain ⟨_,h⟩ := (numbers A _).mp r₀
      obtain ⟨_,d⟩ := (numbers A _).mp ((omega_ord _).1 _ (full _ _) _ l.2.2)
      exact ⟨_,_,_,h,d,d,.inl rfl⟩
    obtain ⟨_,_,p,p₁,u⟩ := mt₀.at_real q e
    obtain rfl := n.unique p₁ o
    exact ((ih _ (mt₀.frm.prior _ _ _ e).2 _ p).mp w).up ht₀ u l.2.2
  intro t
  rcases t.down ht₀ l.2.2 with e|⟨v,e,w⟩
  · obtain rfl := mt₀.inj (e ▸ q) a
    exact .refl _ _
  obtain ⟨word,_,_,p,c,st,_,r'⟩ := mt₀.rows q
  have small := (e.bounds ht₀ l.2.2 st).2
  have inr := (n.inside o).down o n.1
  have limit : ∃ t, AtPos word r t := by
    apply c.find
    refine ⟨inr,?_⟩
    rcases n.2 with v|⟨rfl,rfl⟩
    · exact Prices.later_le v c.finish small o
    exact .inl small
  obtain ⟨_,m⟩ := limit
  rcases r' _ _ m with ⟨_,rfl,_⟩|⟨_,_,_,rfl,u₀,t,v₀⟩
  · exact (opposite (member_ord c.finish small) (first_le (member_ord c.finish small) n.1) small).elim
  obtain rfl := n.unique t o
  obtain rfl := e.unique ht₀ v₀
  have link := (Link.address mt₀.frm.words p).mpr m
  exact (Trace.edge link).trans ((ih _ (mt₀.frm.prior _ _ _ link).2 _ u₀).mpr w)

section
variable {ht₀ : ModelOf numberTruth B.test B.sets}

variable (mt₀ : Matches ht₀ M ι₀ D d p₀ f l₀)
include mt₀

theorem Matches.ground_iff (low : WRel D) (g : D j x) (b : D i y) :
    Trace (lookup p₀) i j ↔ OnPath M ι₀ (zero A) x y := by
  let P (i : Obj A) := ∀ y, D i y → (Trace (lookup p₀) i j ↔ OnPath M ι₀ (zero A) x y)
  have pd : Wide P := by
    intro X Γ p i₀
    refine allObj s ?_
    intro Y Δ π h v t
    let k := i₀.comp (h.ground B)
    exact (low k t).imp ((trace_parent_def s (.const _ _) k (.const _ _)).iff
      (path_low s M ι₀ (.const _ _) (.const _ _) t))
  refine Wide.induct s (P:=P) pd ?_ i y b
  intro n ih z q
  have l := mt₀.ends q
  have tr := mt₀.frm.tree
  constructor
  · intro t
    rcases t.first s tr.inside l.1 tr.low with e|⟨_,e,w⟩
    · subst n
      obtain rfl := mt₀.single g q
      obtain ⟨_,rfl⟩ := (numbers A _).mp ((omega_ord _).1 _ (full _ _) _ l.2.2)
      exact ⟨_,_,_,rfl,rfl,rfl,.inl rfl⟩
    obtain ⟨_,p⟩ := mt₀.all _ (tr.inside _ _ l.1 e)
    have u := (mt₀.bottom q).mpr (.inr ⟨_,e,p⟩)
    exact ((ih _ (tr.back l.1 e) _ p).mp w).up ht₀ u l.2.2
  intro t
  rcases t.down ht₀ l.2.2 with e|⟨v,e,w⟩
  · obtain rfl := mt₀.inj (e ▸ q) g
    exact .refl _ _
  rcases (mt₀.bottom q).mp e with ⟨_,rfl⟩|⟨_,r,d⟩
  · have n := (numeral_ord _ _).1 _ l.2.2 _ (mt₀.over_base q)
    exact (opposite (zero_ord _) (w.le ht₀ n) (mt₀.over_base g)).elim
  exact (Trace.edge r).trans ((ih _ (tr.back l.1 r) _ d).mpr w)
end

end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
