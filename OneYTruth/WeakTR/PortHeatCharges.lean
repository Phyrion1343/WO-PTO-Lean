import OneYTruth.WeakTR.PortOrdinaryPayment

/-! Section 5.3. A bottom ancestor from the earlier block must lie on the path from the new seam to that block's owner. -/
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


variable (cp : BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂)
include cp


theorem BlockCopy.crosses (p : Image g k y v) (q : Image g k' i w) (lt : mem k' k)
    (tr : Trace (lookup p₂) v w) : Trace (lookup p₀) u i := by
  have ok := (cp.map.coordinates p).1.ord cp.map.count
  have n := (cp.map.coordinates p).1
  obtain ⟨j,o,l⟩ := ordinal_next (member_ord ok lt)
  have jk := Prices.later_le l ok lt o
  have ja := jk.chain n cp.map.count
  obtain ⟨r₀,r⟩ := cp.map.full ja cp.map.first
  have a := cp.map.block r (.inr rfl)
  have b := cp.map.from_tile p (Le.up (at_zero (member_ord ok lt)).symm ok lt)
  have le₀ : Le r₀ v := by
    rcases jk with m|rfl
    · exact .inl ((cp.map.lt a p).mpr (.inl m))
    rcases b with m|rfl
    · exact .inl ((tile_before cp.map a p).mp m)
    exact .inr (cp.map.pos.domain.single a p)
  have nv := (cp.map.pos.onto _).mpr ⟨_,p⟩
  have b₀ := (cp.map.lt q a).mpr (.inl l.1)
  have path := cp.tgt.tree.trace_interval s nv tr le₀ (.inl b₀)
  obtain ⟨_,_,ed,_,t,c₀,h₀⟩ :=
    bottom_parent s cp.src.tree cp.map cp.tip.1.1 cp.path ja l r
  have n₀ := cp.map.bound s r
  have foot := path.tail s cp.tgt.tree.inside n₀ cp.tgt.tree.low cp.tgt.tree.single
    (show lookup p₂ r₀ _ from (Encodes.eq cp.ed).symm ▸ h₀) (fun h => SetTree.irrefl _ (h ▸ b₀))
  have ll := t.le s cp.src.tree.inside (cp.src.tree.inside _ _ cp.tip.1.1 ed)
    (member_ord cp.src.tree.ord (cp.src.tree.inside _ _ cp.tip.1.1 ed))
    (fun _ _ h r => cp.src.tree.back h r)
  exact (Trace.edge ed).trans (cp.read_path s (cp.map.block c₀ ll) q foot)

theorem BlockCopy.direct_parent (fire : Belongs (lookup p₀) l₀ u x)
    (p : Trace (lookup p₀) u i) (q : lookup p₀ i x) (n : mem i u) :
    Kind l₀ u (chipG A) ∧ lookup p₀ u i := by
  have h₀ := cp.old n
  have ix := cp.src.tree.back h₀ q
  have no : ¬Trace (lookup p₀) x i := fun t => opposite (member_ord cp.src.tree.ord
    (cp.src.tree.inside _ _ h₀ q)) (t.le s cp.src.tree.inside (cp.src.tree.inside _ _ h₀ q)
      (member_ord cp.src.tree.ord (cp.src.tree.inside _ _ h₀ q))
      (fun _ _ h r => cp.src.tree.back h r)) ix
  have h {j} (r : lookup p₀ u j) := p.tail s cp.src.tree.inside cp.tip.1.1 cp.src.tree.low
    cp.src.tree.single r (fun e => SetTree.irrefl _ (e ▸ n))
  rcases fire with ⟨_,a,_⟩|⟨g,y,a,_,b,_⟩
  · exact (no (h a)).elim
  by_cases eq : y = i
  · exact ⟨g,eq ▸ a⟩
  exact (no ((h a).tail s cp.src.tree.inside (cp.src.tree.inside _ _ cp.tip.1.1 a)
    cp.src.tree.low cp.src.tree.single b eq)).elim

variable (mrk : MarkedBy d l₀ T) (mrk' : MarkedBy d' l₂ T) (bk : Bank cost T (zero A) Θ₀)
include mrk mrk' bk

theorem BlockCopy.inserted (fire : Belongs (lookup p₀) l₀ u x)
    (pr : RedPrice cost p₀ l₀ u m₀) (p : Image g k y v) (own : Image h k' x t)
    (lt : mem k' k) : PaysFor cost d' p₂ l₂ t z v m₀ := by
  rintro w a ⟨n,_,par,chip,earlier⟩ next
  obtain ⟨_,_,_,_,q⟩ := cp.map.all s n
  obtain ⟨_,r',_⟩ := cp.map.canonical s q
  have b := (cp.kind s r').mp chip
  obtain ⟨_,a₁,par₀⟩ := cp.pull r' (cp.root.off_chip cp.src.data.single (.inl b)) par
  obtain ⟨rfl,rfl⟩ := pair_split (cp.map.pos.injective cp.map.order (cp.map.block own (.inr rfl)) a₁)
  have vw := (cp.map.lt r' p).mpr (.inl lt)
  have tr := earlier.resolve_left (fun m => opposite (member_ord cp.tgt.tree.ord n) (.inl m) vw)
  obtain ⟨g₀,h₀⟩ := cp.direct_parent s fire (cp.crosses s p r' lt tr.1) par₀
    (cp.map.coordinates r').2.1
  rcases pr with ⟨h,_⟩|⟨_,_,e,fee⟩
  · exact (tag₀₁ A (pair_split (Kind.unique cp.src.data.single h g₀)).2).elim
  obtain rfl := cp.src.tree.single e h₀
  exact .inr (cp.fee_eq s mrk mrk' bk r' fee next).symm

#print axioms BlockCopy.inserted

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
