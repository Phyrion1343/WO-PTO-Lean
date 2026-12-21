import OneYTruth.WeakTR.PortBlockWeight

/-! Reading bottom paths back inside one copy and across a frozen prefix. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BlockCopy.read_edge (p : Image g k y v) (ok : k = zero A ∨ y ≠ x)
    (a : lookup p₂ v w) : ∃ z, Image g k z w ∧ lookup p₀ y z := by
  rw [Encodes.eq cp.ed] at a
  obtain ⟨_,_,q,t⟩ := a
  obtain ⟨rfl,rfl⟩ := pair_split (cp.map.pos.injective cp.map.order p q)
  rcases t with ⟨_,_,e,r⟩|⟨rfl,j,_,n,_⟩
  · exact ⟨_,r,e⟩
  obtain rfl := ok.resolve_right (fun h => h rfl)
  exact (SetTree.zero _ _ n.1).elim

theorem BlockCopy.read_path (p : Image g k y v) (q : Image g k i w)
    (t : Trace (lookup p₂) v w) : Trace (lookup p₀) y i := by
  let R (v j : Obj A) := Image g k j v
  have low : WRel R := fun a b => image_low s g k b a
  have uniq : Single R := fun _ _ _ a b => (pair_split (cp.map.pos.injective cp.map.order a b)).2
  refine t.lift s cp.tgt.tree.inside ((cp.map.pos.onto _).mpr ⟨_,p⟩) cp.tgt.tree.low low
    cp.src.tree.low uniq p q ?_
  intro a b z n l tr ne r
  have m := (tr.le s cp.tgt.tree.inside n (member_ord cp.tgt.tree.ord n)
    (fun _ _ m h => cp.tgt.tree.back m h)).resolve_right (Ne.symm ne)
  have ok : k = zero A ∨ z ≠ x := (cp.map.coordinates q).2.2.imp_right (fun h => by
    have h' := h.up (member_ord cp.map.ord (cp.map.coordinates r).2.1)
      ((tile_before cp.map q r).mpr m)
    rintro rfl
    exact SetTree.irrefl _ h')
  obtain ⟨_,b,t⟩ := cp.read_edge r ok l
  exact ⟨_,b,.edge t⟩

theorem BlockCopy.frozen (p : Image h k y v) (l : mem i x)
    (t : Trace (lookup p₂) v i) : Trace (lookup p₀) y i := by
  have ni := cp.map.ord.1 _ cp.map.first _ l
  obtain ⟨_,m,⟨n,rfl⟩|⟨r,_⟩⟩ := (cp.map.eq _ _ _).mp p
  · exact cp.read_path s (cp.map.initial s m) (cp.map.initial s ni) t
  have h := cp.src.tree.trace_interval s cp.tip.1.1 cp.path (.inl m) r
  have b := cp.map.initial s cp.map.first
  have u : Le x v := by
    have z := ((cp.map.eq _ _ _).mp p).1
    rcases at_zero (z.ord cp.map.count) with rfl|t₀
    · obtain rfl := cp.map.single _ p (cp.map.original s m)
      exact r
    exact .inl ((cp.map.lt b (cp.map.block p r)).mpr (.inl t₀))
  have m' := cp.tgt.tree.trace_interval s (cp.map.bound s p) t u (.inl l)
  exact h.trans (cp.read_path s b (cp.map.initial s ni) m')

#print axioms BlockCopy.frozen

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
