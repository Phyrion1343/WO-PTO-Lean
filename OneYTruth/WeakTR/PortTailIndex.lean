import OneYTruth.WeakTR.PortSeamList

/-! Arithmetic of deleting the first seam, also valid for nonstandard finite lists in the ambient model. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem precedes (l : mem i (omega A)) (p : mem (zero A) i) :
    ∃ j, Register.Later j i := by
  obtain ⟨n,rfl⟩ := (numbers _ _).mp l
  rcases A.pred n with rfl|⟨k,rfl⟩
  · exact (SetTree.zero _ _ p).elim
  exact ⟨_,(SetTree.successor _ _ _).mpr (.inr rfl),fun _ => (SetTree.successor _ _ _).mp⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem later_same (p : Register.Later a b) (q : Register.Later a c)
    (h : IsOrd b) (v : IsOrd c) : b = c := by
  apply SetTree.ext
  intro z
  exact (before_mem p h z).trans (before_mem q v z).symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem later_le (p : Register.Later a b) (q : Register.Later c d)
    (h : IsOrd b) (v : IsOrd d) : Le b d ↔ Le a c := by
  constructor
  · intro l
    exact q.2 _ (l.down v p.1)
  intro l
  rcases SetTree.Build.compare _ _ h v with k|k|k
  · exact .inl k
  · exact .inr k
  have m := l.up v q.1
  exact (opposite (member_ord h p.1) (p.2 _ k) m).elim

def Drop (h i m : Obj A) := mem (zero A) i ∧
  ∃ k, Register.Later i k ∧ lookup h k m

theorem drop_low (h : Obj A) : WRel (Drop h) := by
  intro X Γ i m a b
  refine (Defined.arithmetic s ((Expr.const _ (zero A)).mem a)).and (exObj s ?_)
  intro Y Δ π n j v
  let t := n.ground B
  exact (Register.later_def s (a.comp t) v).and
    (Defined.arithmetic s ((Expr.const _ h).entry v (b.comp t)))

def Tail (h h' : Obj A) := ∀ i m, lookup h' i m ↔ Drop h i m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tail.unique (t : Tail h h') (q : Tail h g)
    (p : ListAt f u x j a h') (r : ListAt f u x j a g) : h' = g := by
  apply SetTree.ext
  intro z
  constructor
  · intro l
    obtain ⟨i,m,rfl,_⟩ := p.2.1 _ l
    exact SetTree.entry_iff.mp ((q _ _).mpr ((t _ _).mp (SetTree.entry_iff.mpr l)))
  intro l
  obtain ⟨i,m,rfl,_⟩ := r.2.1 _ l
  exact SetTree.entry_iff.mp ((t _ _).mpr ((q _ _).mp (SetTree.entry_iff.mpr l)))

#print axioms later_le
#print axioms Tail.unique
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
