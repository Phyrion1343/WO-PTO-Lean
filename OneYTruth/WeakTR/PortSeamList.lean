import OneYTruth.WeakTR.PortCopyProof

/-! §§1.3 and 3.2. A seam is stored by its predecessor m. Lists are indexed by the copy numbers 1 through n and enumerate the seams in order. -/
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

def CutAt (f u x j m : Obj A) :=
  mem m j ∧ (j = tag₁ A ∨ mem (zero A) m) ∧
    ∀ i, Span m j i → Link f i u x

def ListAt (f u x j n h : Obj A) :=
  mem n (omega A) ∧
  (∀ z, mem z h → ∃ i m, z = pair i m ∧ InPort i n ∧ CutAt f u x j m) ∧
  (∀ i, InPort i n → ∃ m, lookup h i m) ∧ Single (lookup h)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CutAt.first (p : CutAt f u x j m) (z : j = tag₁ A) : m = zero A := by
  subst j
  exact ((SetTree.successor _ _ _).mp p.1).resolve_left (SetTree.zero _ _)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem CutAt.successor (p : CutAt f u x j m) (o : IsOrd j) :
    ∃ k, Register.Later m k ∧ Le k j ∧ Link f k u x := by
  obtain ⟨k,t,h⟩ := ordinal_next (member_ord o p.1)
  have r : Le k j := by
    rcases SetTree.Build.compare _ _ t o with c|c|c
    · exact .inl c
    · exact .inr c
    exact (opposite (member_ord o p.1) (h.2 j c) p.1).elim
  exact ⟨_,h,r,p.2.2 _ ⟨h.1,r⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ListAt.ord (p : ListAt f u x j a h) : IsOrd a :=
  member_ord (omega_ord _) p.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ListAt.at_index (p : ListAt f u x j a h) (q : lookup h i m) :
    InPort i a ∧ CutAt f u x j m := by
  obtain ⟨_,_,c,l,r⟩ := p.2.1 _ (SetTree.entry_iff.mp q)
  obtain ⟨rfl,rfl⟩ := pair_split c
  exact ⟨l,r⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ListAt.empty (f u x j : Obj A) : ListAt f u x j (zero A) (zero A) :=
  ⟨full _ _,fun _ m => (SetTree.zero _ _ m).elim,
    fun _ l => (opposite (zero_ord _) l.2 l.1).elim,
    fun _ _ _ e => (SetTree.zero _ _ (SetTree.entry_iff.mp e)).elim⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ListAt.nil (p : ListAt f u x j (zero A) h) : h = zero A := by
  apply SetTree.ext
  intro z
  refine iff_of_false ?_ (SetTree.zero _ _)
  intro v
  obtain ⟨_,_,_,l,_⟩ := p.2.1 z v
  exact opposite (zero_ord _) l.2 l.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem first_le (o : IsOrd a) (l : mem (zero A) a) : Le (tag₁ A) a := by
  rcases SetTree.Build.compare _ _ (member_ord (omega_ord _) (full A (A.raw.S A.raw.zero))) o
    with h|h|h
  · exact .inl h
  · exact .inr h
  have eq := ((SetTree.successor _ _ _).mp h).resolve_left (SetTree.zero _ _)
  exact (SetTree.irrefl _ (eq ▸ l)).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ListAt.head (p : ListAt f u x j a h) (l : mem (zero A) a) :
    ∃ m, lookup h (tag₁ A) m ∧ CutAt f u x j m := by
  obtain ⟨m,z⟩ := p.2.2.1 _ ⟨z_one A,first_le p.ord l⟩
  exact ⟨_,z,(p.at_index z).2⟩

theorem cutAt_low (f₀ : Shown B Γ p) (u₀ : Shown B Γ q) (x₀ : Shown B Γ l) (j₀ : Shown B Γ α) (m₀ : Shown B Γ β) :
    Defined B Γ (fun τ => CutAt (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (Defined.arithmetic s (m₀.mem j₀))
    (Defined.and (Defined.or (Defined.arithmetic s (j₀.eq (Expr.const _ (tag₁ A))))
      (Defined.arithmetic s ((Expr.const _ (zero A)).mem m₀)))
    (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (span_def s (m₀.comp (m1.ground B)) (j₀.comp (m1.ground B)) h1)
        (link_def s (f₀.comp (m1.ground B)) h1 (u₀.comp (m1.ground B)) (x₀.comp (m1.ground B)))))))

#print axioms CutAt.successor
#print axioms ListAt.head
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
