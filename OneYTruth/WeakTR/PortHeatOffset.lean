import OneYTruth.WeakTR.PortHeatOrdinal

/-! Read the ordinal offset of a hot position independently of the table used to enumerate the upper interval. -/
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


variable (ht : Heating c d u g t a b w)
include ht

theorem index_plus (p : lookup g x i) : Plus c i x := by
  have oc := Le.ord ht.pivot.2 ht.ord
  have ob := ht.index.ordinal ht.order
  let P x := ∀ i, lookup g x i → Plus c i x
  have low : Wide P := by
    intro X Γ z l
    refine allObj s ?_
    intro Y Δ π m j r
    exact (Defined.arithmetic s ((Expr.const _ g).entry (l.comp (m.ground B)) r)).imp
      (plus_low s (.const _ _) r (l.comp (m.ground B)))
  have all : ∀ x, P x := by
    refine Wide.induct s (P:=P) low ?_
    intro x ih i p
    obtain ⟨l,h⟩ := (ht.source _).mp (ht.index.domain.domain p)
    have oi := member_ord ob ((ht.index.onto _).mpr ⟨_,p⟩)
    obtain ⟨v,q⟩ := plus s oc oi
    rcases SetTree.Build.compare _ _ (h.ord ht.ord) q.ord with z|z|z
    · obtain ⟨j,n,r⟩ := sum_before s oi q l z
      obtain ⟨_,_,m,a⟩ := (ht.index.predecessors _ _ p _).mp n
      have e := (ih _ m _ a).unique s (member_ord oi n) r
      exact (SetTree.irrefl _ (e ▸ m)).elim
    · exact z ▸ q
    obtain ⟨_,a,_⟩ := ht.index.at_point ((ht.source _).mpr
      ⟨q.le,.inl (h.down ht.ord z)⟩)
    exact (SetTree.irrefl _ (sum_lt s oi (ih _ z _ a) q ((ht.index.lt ht.order a p).mpr z))).elim
  exact all _ _ p

omit ht

def ShiftRow (c k i j : Obj A) :=
  (mem i c ∧ i = j) ∨ ∃ a n, Plus c k a ∧ IsOrd n ∧ Plus c n i ∧ Plus a n j

theorem shiftRow_low (c₀ : Shown B Γ p) (k₀ : Shown B Γ q) (i₀ : Shown B Γ l) (j₀ : Shown B Γ α) :
    Defined B Γ (fun τ => ShiftRow (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.or (Defined.and (Defined.arithmetic s (i₀.mem c₀))
      (Defined.arithmetic s (i₀.eq j₀)))
    (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (plus_low s (c₀.comp ((m1.trans m2).ground B)) (k₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
        (Defined.and (Defined.arithmetic s (h2.ordinal))
        (Defined.and (plus_low s (c₀.comp ((m1.trans m2).ground B)) h2 (i₀.comp ((m1.trans m2).ground B)))
        (plus_low s (h1.comp (m2.ground B)) h2 (j₀.comp ((m1.trans m2).ground B))))))))


theorem ShiftRow.up (p : Plus c k u) (o : IsOrd c) : ShiftRow c k c u :=
  .inr ⟨_,_,p,zero_ord _,sum_zero s o,sum_zero s p.ord⟩

theorem ShiftRow.single (ok : IsOrd k) : Single (ShiftRow c k) := by
  rintro i j w (⟨l,rfl⟩|⟨a,n,p,o,r,t⟩) (⟨l',rfl⟩|⟨a',n',p',o',r',t'⟩)
  · rfl
  · exact (opposite r'.ord r'.le l).elim
  · exact (opposite r.ord r.le l').elim
  obtain rfl := p.unique s ok p'
  obtain rfl := sum_index s o o' r r'
  exact t.unique s o t'

include ht in
theorem raise_shift (p : Plus c k u) (h : Raise c g t i j) : ShiftRow c k i j := by
  rcases h with q|⟨n,m,r⟩
  · exact .inl q
  have ob := ht.index.ordinal ht.order
  exact .inr ⟨_,_,p,member_ord ob (ht.scale.bound r).1,index_plus s ht m,
    term_plus s ht.scale ob r⟩

#print axioms raise_shift

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
