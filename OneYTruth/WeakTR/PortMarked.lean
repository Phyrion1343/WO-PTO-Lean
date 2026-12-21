import OneYTruth.WeakTR.PortPairing

/-! Identify the actual marked interval even if it comes through a different template or through a seam at a different position. -/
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

def Marked (b t d r e f a k y : Obj A) :=
  ∀ i, Span a k i → ∃ x, AtPos f i x ∧ Change b t d r e i (pair x y)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Marked.letters (h : Marked b t d r e f a k y) (q : Span a k i) :
    Letters f i := by
  obtain ⟨_,v,l⟩ := h _ q
  exact l.letters v

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Marked.bounds (w : WordAt b d r e) (o : IsOrd k) (l : mem m k)
    (h : Marked b t d r e f m k (privateName u v)) :
    u = t ∧ ((v = r ∧ Le d m ∧ Le k e) ∨ (v = zero A ∧ Le k b)) := by
  have split (i) (p : Span m k i) :
      u = t ∧ ((v = r ∧ Span d e i) ∨ (v = zero A ∧ Le i b)) := by
    obtain ⟨_,_,q⟩ := h i p
    rcases change_iff.mp q with ⟨_,c,_⟩|⟨_,c,z⟩|⟨_,c,z⟩
    · exact (private_outer _ _ _ c).elim
    · have a := pair_split (pair_split c).2
      exact ⟨a.1,.inl ⟨a.2,z⟩⟩
    have a := pair_split (pair_split c).2
    exact ⟨a.1,.inr ⟨a.2,z⟩⟩
  obtain ⟨a,p⟩ := split k ⟨l,.inr rfl⟩
  refine ⟨a,?_⟩
  rcases p with ⟨rfl,_,z⟩|h
  · refine .inl ⟨rfl,lower_bound w.left o l ?_,z⟩
    intro i g
    rcases (split i g).2 with h|⟨p,_⟩
    · exact h.2.1
    exact (SetTree.zero _ _ (p ▸ w.2.2.1.down w.pivot w.2.1)).elim
  exact .inr h

def UnsealedFirst (f : Obj A) :=
  ∀ i m k t r, Part f i m k (privateName t r) → mem (zero A) m

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Marked.accepted (w : WordAt b d r e) (q : Word (zero A) a g)
    (n : UnsealedFirst g) (l : Part g j m k (privateName u v))
    (h : Marked b t d r e f m k (privateName u v)) (p : Read g j i z)
    (x₀ : Accepted J t d r e) (y₀ : ∀ m, InPort m b → Accepted J t m m b) :
    i = m ∧ mem (zero A) m ∧ mem m j ∧ J m z := by
  have o := (q.limits l.1).2.2.ord q.finish
  obtain ⟨rfl,p₀⟩ := h.bounds w o (q.limits l.1).2.1
  rcases p₀ with ⟨rfl,u,v⟩|⟨rfl,s⟩
  · exact p.certified q l w u v x₀
  have a₀ := n _ _ _ _ _ l
  have mb : InPort m b := ⟨a₀,.inl (s.down w.1 (q.limits l.1).2.1)⟩
  obtain ⟨eq,v,out,t₀,o₀,rfl⟩ := (Read.iff_part q l).mp p
  subst i
  have r₁ : Clip m m j v := by
    rcases t₀ with ⟨_,h⟩ | ⟨x,_⟩ | ⟨x,_⟩
    · exact .inl ⟨.inr rfl,h⟩
    · exact (SetTree.irrefl _ (x.down (member_ord (member_ord o (q.limits l.1).2.1) a₀) a₀)).elim
    exact (SetTree.zero _ _ (x.down (member_ord (member_ord o (q.limits l.1).2.1) a₀) l.2.1)).elim
  exact ⟨rfl,a₀,l.2.1,y₀ _ mb _ _ _ ⟨.inr rfl,l.2.1,l.2.2.chain s w.1,r₁⟩ _ o₀⟩

#print axioms Marked.accepted
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
