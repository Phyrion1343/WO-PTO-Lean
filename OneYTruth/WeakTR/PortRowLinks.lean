import OneYTruth.WeakTR.PortPositionOrder

/-! §6.1. Lifting the entire lower trace through the shared fibers of its intermediate columns. -/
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

def RowLinks (D : Class₂ A) (b homes tickets f l w : Obj A) :=
  ∀ ⦃u y j v⦄, D u y → Ordinary l y → (Link w j u v ↔
    ∃ i x, Link f i y x ∧ Position b homes tickets y i j ∧ D v x)
open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

variable (tab : Tables e p₁ f' l₁) (au : Audience k₀ D reds e p₁ l₁ d p₀ f l₀)
    (line : RowLinks D b homes tickets f l₀ f')

include src rows bill tab au line

theorem RowLinks.trace (o : IsOrd b) (a₀ : D u y) (a₁ : D v x) (q : Ordinary l₀ y)
    (p : Position b homes tickets y i j) (at₀ : HasPlace f i y)
    (r : Trace (Link f i) y x) : Trace (Link f' j) u v := by
  let P z := Ordinary l₀ z ∧ Trace (Link f i) y z ∧ ∃ w, D w z ∧ Trace (Link f' j) u w
  have low : Wide P := by
    intro X Γ z h
    refine (ordinary_def s (.const _ _) h).and
      ((trace_link_def s (.const _ _) (.const _ _) (.const _ _) h).and (exObj s ?_))
    intro Y Δ π m w a
    exact (au.spine.low a (h.comp (m.ground B))).and
      (trace_link_def s (.const _ _) (.const _ _) (.const _ _) a)
  have l : P x := by
    refine r.through s (S:=P) (src.inside i) (au.spine.ends a₀).2 (link_low s _ _) low
      ⟨q,.refl _ _,_,a₀,.refl _ _⟩ ?_
    rintro a b' n edge _ _ ⟨t,k,w,c,h⟩
    have pos := bill.positions s src rows (au.spine.ends a₀).2 q k o (at₀.ord src.words)
      (.inr rfl) (link_place edge) p
    have ob := src.targets.target edge
    obtain ⟨_,b⟩ := au.ordinary src (src.inside _ _ _ n edge) ob
    exact ⟨ob,k.trans (.edge edge),_,b,h.trans (.edge ((line c t).mpr ⟨_,_,edge,pos,b⟩))⟩
  obtain ⟨_,c,h⟩ := l.2.2
  exact au.spine.inj tab.tree.ord c a₁ ▸ h

include bank₀ next₀

theorem RowLinks.meets (a₀ : D u y) (q : Ordinary l₀ y) (t : Link f' j u v) :
    Meets f' j u v := by
  obtain ⟨i,x,l,p,a₁⟩ := (line a₀ q).mp t
  intro k pos lt
  obtain ⟨r,n,b,h⟩ := p.predecessor s src bill bank₀ next₀ (link_place l) pos lt
  refine line.trace s src rows bill tab au bank₀.base a₀ a₁ q h n ?_
  rcases b with m|rfl
  · exact src.chains _ _ _ l _ (n.pos src.words) m
  exact .edge l

#print axioms RowLinks.meets

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
