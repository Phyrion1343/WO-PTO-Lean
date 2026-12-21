import OneYTruth.WeakTR.PortAlphabet

/-! History trees in the fixed scene of §2.3. A history is a nonempty internally finite list with the exact transitions of the hidden forest. -/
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

namespace Register
variable {m h h' : Obj A} {α β γ : X → Obj A}

abbrev Word (d f : Obj A) := Val.FunctionTo (SetTree.V A) d f
def Present (f i : Obj A) := ∃ x, lookup f i x
def EqualBelow (f g i : Obj A) := ∀ j, mem j i → ∀ x, lookup f j x → lookup g j x
def Later (x y : Obj A) := mem x y ∧ ∀ i, mem i y → mem i x ∨ i = x
def Linked (J : Class₂ A) (f : Obj A) :=
  ∀ i j x y, Later i j → lookup f i x → lookup f j y → J x y
def Legal (J : Class₂ A) (d f : Obj A) :=
  Word d f ∧ Linked J f ∧ ∃ x, lookup f (zero A) x ∧ ¬Bad J x

def Prefix (f g : Obj A) := ∀ i x, lookup f i x → lookup g i x
def Final (f i x : Obj A) := lookup f i x ∧ ∀ j, Present f j → mem j i ∨ j = i

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.num (p : Word d f) (b : lookup f i x) : mem i (omega A) := by
  obtain ⟨n,h,l,_⟩ := p
  exact (omega_ord A).1 _ ((SetTree.finite _).mp h) _ (l.domain b)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.ord (p : Word d f) (b : lookup f i x) : IsOrd i :=
  member_ord (omega_ord _) (p.num b)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.get (p : Word d f) (b : lookup f i x) (k : mem j i) : Present f j := by
  obtain ⟨n,h,l,_⟩ := p
  obtain ⟨y,c,_⟩ := l.2 j ((member_ord (omega_ord _) ((SetTree.finite _).mp h)).1 _ (l.domain b) _ k)
  exact ⟨_,c⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.in_set (p : Word d f) (b : lookup f i x) : mem x d := by
  obtain ⟨_,_,_,l⟩ := p
  exact l _ _ b

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.unique (p : Word d f) (b : lookup f i x) (k : lookup f i y) : x = y := by
  obtain ⟨_,_,l,_⟩ := p
  exact l.single b k

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.sub (p : Word d f) (e : Prefix f g) : ∀ z, mem z f → mem z g := by
  obtain ⟨_,_,l,_⟩ := p
  intro z t
  obtain ⟨i,x,_,h⟩ := l.1 z t
  exact (SetTree.pair_iff.mp h).symm ▸ SetTree.entry_iff.mp (e i x ⟨_,t,h⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem EqualBelow.symm (h : EqualBelow f g i) (u : Word d f) (v : Word d g)
    (e : lookup f i x) : EqualBelow g f i := by
  intro j l y t
  obtain ⟨z,k⟩ := u.get e l
  exact v.unique (h j l z k) t ▸ k

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem final (p : Legal J d f) : ∃ i x, Final f i x := by
  obtain ⟨⟨n,h,l,_⟩,_,x,v,_⟩ := p
  obtain ⟨m,rfl⟩ := (numbers _ _).mp ((SetTree.finite _).mp h)
  rcases A.pred m with rfl|⟨k,rfl⟩
  · exact (SetTree.zero _ _ (l.domain v)).elim
  obtain ⟨y,e,_⟩ := l.2 _ ((SetTree.successor A k _).mpr (.inr rfl))
  exact ⟨_,_,e,fun _ ⟨_,t⟩ => (SetTree.successor A k _).mp (l.domain t)⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem next_index (p : mem i (omega A)) : ∃ j, Later i j ∧ mem j (omega A) := by
  obtain ⟨m,rfl⟩ := (numbers _ _).mp p
  exact ⟨_,⟨(SetTree.successor A m _).mpr (.inr rfl),fun _ => (SetTree.successor _ _ _).mp⟩,full _ _⟩

#print axioms final
end Register
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
