import OneYTruth.WeakTR.PortStaticReduction
import OneYTruth.WeakTR.TicketBank

/-! Ordered child sums for the last paragraph of §3.2. Each jump adds one power of omega. -/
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

namespace Prices
open Spacing
variable {op R₀ R₁ : Class₂ A} {T cap cap' m₀ m₁ P₀ P₁ Q₀ Q₁ H₀ H₁ : Obj A}

/-- A partial sum at the end of each prefix, including the empty prefix.
If a position is not a child there is no summand. -/
def Jump (op R₀ : Class₂ A) (i a b : Obj A) :=
  ((∀ j, ¬R₀ i j) ∧ a = b) ∨ ∃ j, R₀ i j ∧ op j (pair a b)

structure Tally (op R₀ : Class₂ A) (d f : Obj A) : Prop where
  first : lookup f (zero A) (zero A)
  unique : Single (lookup f)
  next : ∀ i v, mem i d → mem v (omega A) → Register.Later i v →
    ∀ a, lookup f i a → ∃ b, lookup f v b ∧ Jump op R₀ i a b

def Sum (op R₀ : Class₂ A) (d x : Obj A) :=
  ∃ f, Tally op R₀ d f ∧ lookup f d x

structure Valid (R₀ : Class₂ A) (d T : Obj A) : Prop where
  low : WRel R₀
  single : ∀ ⦃i j k⦄, mem i d → R₀ i j → R₀ i k → j = k
  small : ∀ ⦃i j⦄, mem i d → R₀ i j → mem j T

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem later_le (p : Register.Later i v) (o : IsOrd d) (n : mem i d)
    (ord : IsOrd v) : Le v d := by
  rcases SetTree.Build.compare _ _ ord o with t|t|t
  · exact .inl t
  · exact .inr t
  exact (opposite (member_ord o n) (p.2 _ t) n).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem below_finite (p : Le i d) (n : mem d (omega A)) : mem i (omega A) :=
  p.up (omega_ord _) n

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Tally.cut (q : Tally op R₀ d f) (p : Le i d) (o : IsOrd d) :
    Tally op R₀ i f :=
  ⟨q.first,q.unique,fun _ _ n => q.next _ _ (p.down o n)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Valid.cut (q : Valid R₀ d T) (p : Le i d) (o : IsOrd d) : Valid R₀ i T :=
  ⟨q.low,fun _ _ _ n => q.single (p.down o n),fun _ _ n => q.small (p.down o n)⟩

variable (bank₀ : Bank op T (zero A) cap) (valid : Valid R₀ d T)
include bank₀ valid

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Jump.in_cap (p : Jump op R₀ i a b) (m : mem i d) (n : mem a cap) :
    mem b cap := by
  rcases p with ⟨_,rfl⟩|⟨_,r,t⟩
  · exact n
  exact bank₀.single (valid.small m r) n t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Jump.single (p : Jump op R₀ i a b) (q : Jump op R₀ i a c)
    (m : mem i d) : b = c := by
  rcases p with ⟨z,rfl⟩|⟨j,r,t⟩
  · exact (q.resolve_right (fun ⟨_,r,_⟩ => z _ r)).2
  obtain ⟨_,u,l⟩ := q.resolve_left (fun e => e.1 _ r)
  obtain rfl := valid.single m r u
  have k := valid.small m r
  exact ((bank₀.rule j k _ _).mp t).unique ((bank₀.rule j k _ _).mp l)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem jump_exists (m : mem i d) (n : mem a cap) : ∃ b, Jump op R₀ i a b := by
  by_cases p : ∃ j, R₀ i j
  · obtain ⟨j,r⟩ := p
    obtain ⟨b,_,w⟩ := bank₀.inside _ (valid.small m r) _ n
    exact ⟨b,.inr ⟨_,r,w⟩⟩
  exact ⟨a,.inl ⟨fun j r => p ⟨j,r⟩,rfl⟩⟩

#print axioms Jump.single

end Prices
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
