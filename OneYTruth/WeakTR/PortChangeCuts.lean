import OneYTruth.WeakTR.PortMove

/-! Cut maps for §1.3 and §1.4. Every new position is assigned to an old position, allowing repeated real positions at a hot seam. -/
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

def Place (D : Class₂ A) (l i j : Obj A) :=
  InPort i l ∧ ∀ a a', Le a l → D a a' → (mem a i ↔ mem a' j) ∧ (Le i a ↔ Le j a')

structure CutsMap (D : Class₂ A) (l l' : Obj A) : Prop where
  single : Single D
  finish : IsOrd l'
  start : D (zero A) (zero A)
  stop : D l l'
  full : ∀ a, Le a l → ∃ c, D a c ∧ Le c l'
  lt : ∀ ⦃a b a' b'⦄, Le b l → D a a' → D b b' → mem a b → mem a' b'
  onto : ∀ j, InPort j l' → ∃ i, Place D l i j

def OnLetters (K : Class₂ A) (f : Obj A) :=
  ∀ a b x, mem (triple a b (Addr x)) f → ∃ y, K x y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OnLetters.full (k : OnLetters K f) (p : mem (triple a b x) f) :
    ∃ y, ChangeLetter K x y := by
  by_cases h : ∃ u, x = Addr u
  · obtain ⟨u,rfl⟩ := h
    obtain ⟨y,v⟩ := k _ _ _ p
    exact ⟨_,.inl ⟨_,_,rfl,rfl,v⟩⟩
  exact ⟨_,.inr ⟨fun u v => h ⟨u,v⟩,rfl⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.both (p : Word (zero A) d f) (v : mem (triple a b x) f) :
    Le a d ∧ Le b d :=
  let z := p.limits v
  ⟨.inl (z.2.2.down p.finish z.2.1),z.2.2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.part (t : Transport D K f g) (p : Word (zero A) d f)
    (n : Place D d i j) :
    Part g j a' b' y ↔ ∃ a b x, Part f i a b x ∧ D a a' ∧ D b b' ∧ ChangeLetter K x y := by
  constructor
  · rintro ⟨g₀,l,m⟩
    obtain ⟨a,b,x,q,c,w,h⟩ := t.spec.mp g₀
    obtain ⟨u,v⟩ := p.both q
    exact ⟨_,_,_,⟨q,((n.2 _ _ u c).1).mpr l,((n.2 _ _ v w).2).mpr m⟩,c,w,h⟩
  rintro ⟨a,b,x,⟨q,l,m⟩,c,w,h⟩
  obtain ⟨u,v⟩ := p.both q
  exact ⟨t.spec.mpr ⟨_,_,_,q,c,w,h⟩,((n.2 _ _ u c).1).mp l,((n.2 _ _ v w).2).mp m⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.read (t : Transport D K f g) (p : Word (zero A) d f)
    (n : Place D d i j) (o : CutsMap D d e) :
    AtPos g j y ↔ ∃ x, AtPos f i x ∧ ChangeLetter K x y := by
  constructor
  · rintro ⟨_,_,m⟩
    obtain ⟨a,b,x,l,_,_,w⟩ := (t.part p n).mp m
    exact ⟨_,⟨_,_,l⟩,w⟩
  rintro ⟨x,⟨a,b,m⟩,h⟩
  obtain ⟨u,v⟩ := p.both m.1
  obtain ⟨_,a₀,_⟩ := o.full _ u
  obtain ⟨_,b₀,_⟩ := o.full _ v
  exact ⟨_,_,(t.part p n).mpr ⟨_,_,_,m,a₀,b₀,h⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.address (t : Transport D K f g) (p : Word (zero A) d f)
    (n : Place D d i j) (o : CutsMap D d e) :
    Address g j y ↔ ∃ x, Address f i x ∧ K x y := by
  rw [Address,t.read p n o]
  constructor
  · rintro ⟨x,l,⟨u,v,rfl,h,z⟩|⟨m,h⟩⟩
    · obtain rfl := (pair_split h).2
      exact ⟨_,l,z⟩
    exact (m _ h.symm).elim
  exact fun ⟨x,l,h⟩ => ⟨_,l,.inl ⟨_,_,rfl,rfl,h⟩⟩

#print axioms Transport.address
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
