import OneYTruth.WeakTR.PortDivisionRows

/-! A later copy of an earlier chip can only be charged anew at the cut itself. The cut was already an ancestor. -/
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


variable (div₀ : Division d p₀ f l₀ x m c a' g h d' p₂ W₀ l₂)
include div₀

variable (rs₀ : RepSet h reds reds') (st : Staff k₀ d p₀ f l₀ reds)

variable (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

theorem Division.pull_under (p : Image h k y v) (q : Image h k' i w)
    (t : Under (lookup p₂) v w) : Under (lookup p₀) y i := by
  let R (u j : Obj A) := Image h k j u
  have low : WRel R := fun a b => image_low s h k b a
  have uniq : Single R := fun _ _ _ a b => div₀.map.origin_eq s a b
  have step (a b z : Obj A) (_ : mem a d') (l : lookup p₂ a b)
      (_ : Trace (lookup p₂) a w) (_ : a ≠ w) (a₀ : R a z) :
      ∃ j, R b j ∧ Trace (lookup p₀) z j := by
    obtain ⟨_,r,u⟩ := (div₀.mirror_parent s a₀).mp l
    exact ⟨_,u,.edge r⟩
  have end₀ : ∃ j, R w j := by
    refine t.1.induct s (S:=fun w => ∃ j, R w j) div₀.tgt.tree.inside (div₀.map.bound s p)
      ?_ ⟨_,p⟩ ?_
    · intro X Γ z a
      refine exObj s ?_
      intro Y Δ π m j l
      exact low (a.comp (m.ground B)) l
    rintro a b _ e ⟨_,a₀⟩
    obtain ⟨_,_,u⟩ := (div₀.mirror_parent s a₀).mp e
    exact ⟨_,u⟩
  obtain ⟨j,r⟩ := end₀
  obtain rfl := div₀.map.origin_eq s q r
  exact ⟨t.1.lift s div₀.tgt.tree.inside (div₀.map.bound s p) div₀.tgt.tree.low low
    div₀.src.tree.low uniq p r step,(image_strict s div₀.map r p).mpr t.2⟩

theorem Division.due_order (p : Image h k y v) (q : Image h k' i w)
    (owner : Image h k r u) (other : Image h k' r u) (par : lookup p₀ i r)
    (ord : Ordinary l₀ y) (chip : Kind l₀ i (chipF A))
    (t : mem v w ∨ Under (lookup p₂) v w) : mem y i ∨ Under (lookup p₀) y i := by
  rcases t with lt|t
  · obtain ⟨_,ny,_⟩ := (div₀.map.eq _ _ _).mp p
    obtain ⟨_,ni,_⟩ := (div₀.map.eq _ _ _).mp q
    rcases SetTree.Build.compare _ _ (member_ord div₀.map.ord ny)
      (member_ord div₀.map.ord ni) with l|l|l
    · exact .inl l
    · exact (Ordinary.off_chip div₀.src.data.single ord (.inl chip) l.symm).elim
    rcases SetTree.Build.compare _ _ (member_ord div₀.map.ord ni)
      (member_ord div₀.map.ord div₀.map.first) with z|z|z
    · have m := div₀.map.fixed ((div₀.map.eq _ _ _).mp p).1 z
      obtain rfl := div₀.map.single _ (div₀.map.fixed ((div₀.map.eq _ _ _).mp q).1 z) q
      exact (opposite (member_ord div₀.map.ord ni)
        (.inl ((image_strict s div₀.map p m).mpr lt)) l).elim
    · subst i
      obtain ⟨_,last,path⟩ := div₀.ex.1
      exact .inr ⟨div₀.src.tree.trace_interval s last.1 path (last.2 _ ny) (.inl l),l⟩
    obtain ⟨_,e,b⟩ := div₀.ex.child s div₀.src ni z
    obtain rfl := div₀.src.tree.single par e
    obtain rfl := (div₀.map.block_unique owner b other b).1
    exact (opposite (member_ord div₀.map.ord ni)
      (.inl ((image_strict s div₀.map p q).mpr lt)) l).elim
  exact .inr (div₀.pull_under s p q t)

#print axioms Division.due_order

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
