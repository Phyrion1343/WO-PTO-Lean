import OneYTruth.WeakTR.PortWeightLow

/-! Transport (8) through a partial order isomorphism of bottom child lists. Only entries for direct g children count. -/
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

variable (src : Frame d p₀ f l₀) (mrk : MarkedBy d l₀ T)
    (tgt : Frame e p₁ f' l₁) (mrk' : MarkedBy e l₁ T) (bk : Bank op T (zero A) cap)
include src mrk tgt mrk' bk

theorem fee_carry (corr : Correspond D d p₀ i e p₁ v)
    (ch : ∀ {j u m}, D j u → lookup p₀ j i →
      (lookup l₀ j (pair (chipG A) m) ↔ lookup l₁ u (pair (chipG A) m)))
    (p : Fee op d p₀ l₀ i x) (q : Fee op e p₁ l₁ v y) : x = y := by
  obtain ⟨d',ts⟩ := direct_terms s src mrk (.inr rfl) i
  obtain ⟨e',us⟩ := direct_terms s tgt mrk' (.inr rfl) v
  let E (j u : Obj A) := D j u ∧ mem j d'
  have eq {j u m} (r : D j u) :
      DirectG d p₀ l₀ i j m ↔ DirectG e p₁ l₁ v u m := by
    constructor
    · rintro ⟨_,h,k⟩
      exact ⟨(corr.ends r).2,(corr.edge r).mp h,(ch r h).mp k⟩
    rintro ⟨_,h,k⟩
    have z := (corr.edge r).mpr h
    exact ⟨(corr.ends r).1,z,(ch r z).mpr k⟩
  have pr : Pairs E (DirectG d p₀ l₀ i) (DirectG e p₁ l₁ v) d' e' := by
    refine ⟨fun j u => (corr.low j u).and (Defined.arithmetic s (j.mem (.const _ d'))),
      ?_,fun r l => corr.lt r.1 l.1,fun r => eq r.1⟩
    rintro j u ⟨r,m⟩
    obtain ⟨_,t⟩ := (ts.exactDom _).mp m
    exact ⟨m,(us.exactDom _).mpr ⟨_,(eq r).mp t⟩⟩
  refine pr.equal_weight s ts bk us ?_ ?_ p q
  · intro j m
    obtain ⟨_,t⟩ := (ts.exactDom _).mp m
    obtain ⟨_,r⟩ := corr.left t.1 t.2.1
    exact ⟨_,r,m⟩
  intro u m
  obtain ⟨_,t⟩ := (us.exactDom _).mp m
  obtain ⟨_,r⟩ := corr.right t.1 t.2.1
  exact ⟨_,r,(ts.exactDom _).mpr ⟨_,(eq r).mpr t⟩⟩

theorem fee_divide (sm : AddressMap z d a b g e h) (ed : SiblingEdges p₀ g h p₁)
    (lab : SiblingData l₀ g z m e l₁) (t : Image h k i v) (l : Le z i)
    (p : Fee op d p₀ l₀ i x) (q : Fee op e p₁ l₁ v y) : x = y := by
  have c := image_children s sm ed src t l
  refine fee_carry s src mrk tgt mrk' bk c ?_ p q
  intro j u m' r edge
  obtain ⟨_,_,a⟩ := src.mark (c.ends r).1
  have n := src.tree.back (c.ends r).1 edge
  have ne : j ≠ z := by
    have a' := l.up (member_ord src.tree.ord (c.ends r).1) n
    rintro rfl
    exact SetTree.irrefl _ a'
  have b := ((lab.at_tile s sm r src.data.single a).resolve_right (fun q => ne q.1)).2
  exact ⟨fun d => src.data.single a d ▸ b,fun d => tgt.data.single b d ▸ a⟩

#print axioms fee_divide

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
