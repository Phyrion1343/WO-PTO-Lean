import OneYTruth.WeakTR.PortRowFrame

/-! §§4.1 and 6.1. A visible exit cannot sit under a red g. The active red chips become solid. -/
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

def ChipView (reds bound f l i u x k : Obj A) :=
  (mem x reds → Kind l i (solid A) ∧ SizeAt f i bound ∧ Owned f i u bound) ∧
  (¬mem x reds → Kind l i k ∧ ∃ c, HeightAt f u c ∧ SizeAt f i c ∧ Owned f i u c)

def Payload (D : Class₂ A) (bound reds p l w t : Obj A) :=
  (∀ ⦃i v u x k⦄, D i v → D u x → Belongs (lookup p) l v x → Kind l v k →
    ChipView reds bound w t i u x k) ∧
  (∀ ⦃i v u x⦄, D i v → D u x → ViaT (lookup p) l v x → Kind l v (exitT A) →
    Kind t i (exitT A) ∧ SizeAt w i (tag₁ A) ∧ Owned w i u (tag₁ A))

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

variable (tab : Tables e p₁ f' l₁) (au : Audience k₀ D reds e p₁ l₁ d p₀ f l₀)
    (line : RowLinks D b homes tickets f l₀ f')

variable (szs : RowSizes D b bound homes reds tickets f l₀ f' l₁)
    (ob : IsOrd bound) (large : mem cap bound) (positive : mem (zero A) b)

variable (st : Staff k₀ d p₀ f l₀ reds)
    (showP : Payload D bound reds p₀ l₀ f' l₁)

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Belongs.before (o : Preorder (lookup p₀) d) (n : mem v d)
    (q : Belongs (lookup p₀) l₀ v x) : mem x v := by
  rcases q with ⟨_,t,_⟩|⟨_,_,t,_,u,_⟩
  · exact o.back n t
  exact (member_ord o.ord n).1 _ (o.back n t) _ (o.back (o.inside _ _ n t) u)

theorem Belongs.route (q : Belongs (lookup p₀) l₀ v x) :
    Trace (lookup p₀) v x := by
  rcases q with ⟨_,t,_⟩|⟨_,_,t,_,u,_⟩
  · exact .edge t
  exact (Trace.edge t).trans (.edge u)

include src tab au

omit src in
theorem Audience.edge (t : D i v) (r : D j w) :
    lookup p₀ v w ↔ lookup p₁ i j := by
  rw [au.spine.parent t]
  constructor
  · rintro ⟨_,a,q⟩
    exact au.spine.inj tab.tree.ord q r ▸ a
  exact fun a => ⟨_,a,r⟩

omit tab in
theorem Audience.active (t : D i v) (q : Belongs (lookup p₀) l₀ v x)
    (r : mem x reds) (n : Rest d p₀ f l₀ x k₀ z) : mem z v :=
  n.1.after src (au.spine.ends t).2 (fun a => au.not_asleep t ⟨_,_,r,n,a⟩)
    (Belongs.before src.tree (au.spine.ends t).2 q)

include st

omit tab in
theorem Audience.no_red_exit (t : D i v) (q : ViaT (lookup p₀) l₀ v x) : ¬mem x reds := by
  rintro r
  obtain ⟨z,n,y⟩ := st _ r
  obtain ⟨j,b,a,h⟩ := q
  obtain ⟨_,_,m⟩ := (au.spine.parent t).mp b
  exact y _ ⟨(au.spine.ends m).2,au.active src m (.inr ⟨a,h⟩) r n,a,h⟩ _ (au.spine.ends t).2 b

omit st
include szs

omit src tab au in
theorem RowSizes.normal (t : D u x) (q : Kind l₀ x (normal A)) (h : ¬mem x reds) :
    Kind l₁ u (normal A) := by
  obtain ⟨_,v,w⟩ := szs t (.inl q)
  by_cases l : mem x homes
  · exact (v ⟨l,h⟩).1
  exact (w l).1 _ q

include showP

omit src in
theorem Payload.viaG (t : D i v) (p : D u x) (a : ViaG (lookup p₀) l₀ v x)
    (r : ¬mem x reds) : ViaG (lookup p₁) l₁ i u := by
  obtain ⟨w,b,q,c⟩ := a
  obtain ⟨_,k,n⟩ := (au.spine.parent t).mp b
  exact ⟨_,k,((showP.1 n p (.inl ⟨q,c⟩) q).2 r).1,(au.edge tab n p).mp c.1,
    szs.normal p c.2 r⟩
end

#print axioms Audience.no_red_exit
#print axioms Payload.viaG

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
