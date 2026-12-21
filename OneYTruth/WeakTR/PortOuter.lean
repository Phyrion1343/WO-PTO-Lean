import OneYTruth.WeakTR.PortTableRead

/-! Local semantics of external letters, with the arity of an issuance counted in the original coordinates. -/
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

noncomputable def outer (x : Obj A) := pair (tag₂ A) x
noncomputable def formal (A : Numbers B) := outer (tag₀ A)
noncomputable def star (A : Numbers B) := outer (tag₁ A)
noncomputable def head (A : Numbers B) := outer (tag₂ A)

/-- An external action on an actual (possibly limit) position j. -/
def External (J : Class₂ A) (f j k z : Obj A) :=
  (AtPos f j (formal A) ∨ AtPos f j (star A)) ∧
  mem (zero A) k ∧ mem k j ∧ (∀ i x, Address f i x → Le i k) ∧ J k z

def Outside (x : Obj A) := x = formal A ∨ x = star A ∨ x = head A

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Outside.ne (u : Outside x) (y : Obj A) : x ≠ Addr y := by
  rcases u with rfl|rfl|rfl <;> exact fun l => tag₀₂ A (pair_split l).1.symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem private_ne (t r x : Obj A) : privateName t r ≠ Addr x :=
  fun l => tag₀₁ A (pair_split l).1.symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem private_outer (t r x : Obj A) : privateName t r ≠ outer x :=
  fun l => tag₁₂ A (pair_split l).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem External.mono (h : External J f j k z) (p : ∀ i x, J i x → K i x) :
    External K f j k z :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,p _ _ h.2.2.2.2⟩

/-- All real addresses form a prefix. This invariant, rather than an
assumption that every retained position is real, bounds its length. -/
def Initial (f : Obj A) :=
  ∀ i j x, Address f j x → InPort i j → ∃ y, Address f i y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Initial.bound (u : Initial f) (p : Word (zero A) e f)
    (q : AtPos f j x) (n : ∀ y, x ≠ Addr y) (l : mem (zero A) j)
    (i y : Obj A) (h : Address f i y) : mem i j := by
  obtain ⟨_,_,k⟩ := q
  obtain ⟨_,_,t⟩ := h
  rcases SetTree.Build.compare _ _ ((p.span t).2.ord p.finish)
    ((p.span k).2.ord p.finish) with a|a|a
  · exact a
  · obtain ⟨_,z⟩ := u _ _ _ ⟨_,_,t⟩ ⟨l,.inr a.symm⟩
    exact (n _ (p.unique ⟨_,_,k⟩ z)).elim
  obtain ⟨_,z⟩ := u _ _ _ ⟨_,_,t⟩ ⟨l,.inl a⟩
  exact (n _ (p.unique ⟨_,_,k⟩ z)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Initial.private_bound (u : Initial f) (p : Word (zero A) e f)
    (q : Part f j m k (privateName t r)) (i y : Obj A) (h : Address f i y) :
    Le i m := by
  have z := u.bound p ⟨_,_,q⟩ (private_ne _ _) (p.span q).1 i y h
  obtain ⟨_,_,a⟩ := h
  rcases SetTree.Build.compare _ _ ((p.span a).2.ord p.finish)
    (member_ord ((p.span q).2.ord p.finish) q.2.1) with l|l|l
  · exact .inl l
  · exact .inr l
  have v : AtPos f i (privateName t r) :=
    ⟨_,_,q.1,l,.inl (q.2.2.down ((p.limits q.1).2.2.ord p.finish) z)⟩
  exact (private_ne _ _ _ (p.unique v ⟨_,_,a⟩)).elim

#print axioms Initial.private_bound
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
