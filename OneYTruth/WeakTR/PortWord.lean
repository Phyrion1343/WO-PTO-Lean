import OneYTruth.WeakTR.PortFiniteMap

/-! §§1.1 and 2.1. A word consists of finitely many disjoint intervals. Adjacent intervals are never identified by equality of their letters. -/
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

def Part (f i a b x : Obj A) := mem (triple a b x) f ∧ Span a b i
def AtPos (f i x : Obj A) := ∃ a b, Part f i a b x

structure Word (d e f : Obj A) : Prop where
  finish : IsOrd e
  order : Le d e
  finite : IsFinite f
  bounded : ∀ y, mem y f → ∃ a b x, y = triple a b x ∧ Le d a ∧ mem a b ∧ Le b e
  reads : ∀ i, Span d e i → ∃ a b x, Part f i a b x
  single : ∀ i a b x a' b' y, Part f i a b x → Part f i a' b' y → a = a' ∧ b = b' ∧ x = y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem between (o : IsOrd e) (p : Le d a) (q : Le b e) (r : Span a b i) :
    Span d e i := ⟨p.up (r.2.ord (q.ord o)) r.1,r.2.chain q o⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem sides (u : IsOrd e) (v : Le d k) (r : Le k e) :
    Span d e i ↔ Span d k i ∨ Span k e i := by
  constructor
  · intro h
    rcases SetTree.Build.compare _ _ (h.2.ord u) (r.ord u) with p|p|p
    · exact .inl ⟨h.1,.inl p⟩
    · exact .inl ⟨h.1,.inr p⟩
    exact .inr ⟨p,h.2⟩
  exact Or.rec (between u (.inr rfl) r) (between u v (.inr rfl))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem opposite (o : IsOrd b) (l : Le i b) (v : mem b i) : False :=
  SetTree.irrefl _ (l.down o v)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.limits (p : Word d e f) (m : mem (triple a b x) f) : Le d a ∧ mem a b ∧ Le b e := by
  obtain ⟨_,_,_,v,h⟩ := p.bounded _ m
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj v
  exact h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.span (q : Word d e f) (p : Part f i a b x) : Span d e i :=
  between q.finish (q.limits p.1).1 (q.limits p.1).2.2 p.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.find (q : Word d e f) (p : Span d e i) : ∃ x, AtPos f i x := by
  obtain ⟨a,b,x,v⟩ := q.reads _ p
  exact ⟨_,a,b,v⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Word.unique (q : Word d e f) (p : AtPos f i x) (t : AtPos f i y) : x = y := by
  obtain ⟨_,_,p⟩ := p
  obtain ⟨_,_,t⟩ := t
  exact (q.single _ _ _ _ _ _ _ p t).2.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem empty_word (o : IsOrd a) : Word a a (zero A) :=
  ⟨o,.inr rfl,SmallSet.empty _,fun _ v => (SetTree.zero _ _ v).elim,
    fun _ h => (opposite o h.2 h.1).elim,fun _ _ _ _ _ _ _ h => (SetTree.zero _ _ h.1).elim⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem constant (o : IsOrd b) (l : mem a b) (x : Obj A) :
    ∃ f, Word a b f ∧ (∀ i, Span a b i → Part f i a b x) ∧
      ∀ z, mem z f ↔ z = triple a b x := by
  obtain ⟨f,h⟩ := SetTree.adjoin (zero A) (triple a b x)
  have e (z) := (h z).trans (or_iff_right (SetTree.zero _ _))
  have w (i) (p : Span a b i) : Part f i a b x := ⟨(e _).mpr rfl,p⟩
  refine ⟨f,⟨o,.inl l,SmallSet.add (SmallSet.empty _) h,?_,fun i t => ⟨_,_,_,w i t⟩,?_⟩,w,e⟩
  · exact fun _ p => ⟨_,_,_,(e _).mp p,.inr rfl,l,.inr rfl⟩
  exact fun _ _ _ _ _ _ _ p q => triple_inj (((e _).mp p.1).trans ((e _).mp q.1).symm)

#print axioms constant
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
