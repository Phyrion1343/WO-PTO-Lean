import OneYTruth.WeakTR.PortLengthLow

/-! Sleeping Packets §3.1. A frozen word has R on (d,r] and stars on (r,e]. An answer uses just the still present slice, which may have lost either end. -/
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

namespace Seal
open Lengths
variable {m r m' r' e' i' j' k' a' b' : Obj A} {α β γ δ : X → Obj A}

def WordAt (b d r e : Obj A) :=
  IsOrd b ∧ mem (zero A) d ∧ Le d r ∧ Le r e ∧ Le e b

def Measure (d r e i j : Obj A) := Length d r i ∧ Length r e j

/-- The actual intersection of the R portion with the retained interval (m,k]. -/
def Clip (r m k r' : Obj A) :=
  (Le r m ∧ r' = m) ∨ (Le m r ∧ Le r k ∧ r' = r) ∨ (Le k r ∧ r' = k)

/-- In case a the cut is k < J. In case b the rightmost retained R
is the predecessor of the actual seam, possibly m itself. -/
def Answer (b d r e m r' e' : Obj A) :=
  Le d m ∧ ∃ j, mem m j ∧ Le j e ∧
    ((mem r j ∧ Le m e' ∧ mem e' j ∧ Clip r m e' r') ∨
     (Le j r ∧ e' = b ∧ ∃ k, Le k j ∧ Register.Later r' k ∧ Le m r'))

variable (w₀ : WordAt b d r e)
include w₀
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WordAt.right : IsOrd e := w₀.2.2.2.2.ord w₀.1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WordAt.pivot : IsOrd r := w₀.2.2.2.1.ord w₀.right

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WordAt.left : IsOrd d := w₀.2.2.1.ord w₀.pivot

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem WordAt.reply (h : Answer b d r e m r' e') :
    WordAt b m r' e' := by
  obtain ⟨l,j,t,u,v⟩ := h
  have o := u.ord w₀.right
  refine ⟨w₀.1,l.down (member_ord o t) w₀.2.1,?_⟩
  rcases v with ⟨_,m₀,q,a⟩|⟨a,rfl,k,j₀,v,m₀⟩
  · have p : Le e' b := .inl (w₀.2.2.2.2.down w₀.1 (u.down w₀.right q))
    rcases a with ⟨_,rfl⟩|⟨g,y,rfl⟩|⟨_,rfl⟩
    · exact ⟨.inr rfl,m₀,p⟩
    · exact ⟨g,y,p⟩
    exact ⟨m₀,.inr rfl,p⟩
  exact ⟨m₀,.inl (w₀.2.2.2.2.down w₀.1 (u.down w₀.right (j₀.down o v.1))),.inr rfl⟩

theorem WordAt.measured : ∃ i j, Measure d r e i j ∧ IsOrd i ∧ IsOrd j := by
  obtain ⟨i,u⟩ := length s d w₀.pivot
  obtain ⟨j,v⟩ := length s r w₀.right
  exact ⟨i,j,⟨u,v⟩,u.ord s w₀.pivot,v.ord s w₀.right⟩

theorem WordAt.descend (h : Answer b d r e m r' e')
    (p : Measure d r e i j) (q : Measure m r' e' i' j') : lowers i j i' j' := by
  have v := w₀.pivot
  obtain ⟨l,x,t,u,f⟩ := h
  have o := u.ord w₀.right
  have first (w : mem r' r) (k : Le m r') : lowers i j i' j' :=
    .inl (p.1.strict s q.1 v l w (l.up v (k.up v w)))
  rcases f with ⟨r₀,m₀,h,a⟩|⟨w,rfl,k,j₀,b₀,m₀⟩
  · have z := u.down w₀.right h
    have y := u.down w₀.right r₀
    have y₀ (a : Le r r') (b₀ : Le i' i) : lowers i j i' j' := by
      rcases b₀ with g|g
      · exact .inl g
      exact .inr ⟨g,p.2.strict s q.2 w₀.right a z y⟩
    rcases a with ⟨g,rfl⟩|⟨g,y,rfl⟩|⟨g,rfl⟩
    · apply y₀ g
      rcases at_zero (q.1.ord s (member_ord o t)) with a|a
      · rw [← a]
        exact Or.symm (at_zero (p.1.ord s v))
      obtain ⟨D,G,C,H⟩ := q.1
      obtain ⟨x,b⟩ := (H.onto _).mp a
      obtain ⟨l,h⟩ := (C _).mp (H.domain.domain b)
      exact (SetTree.irrefl _ (h.down (member_ord o t) l)).elim
    · exact y₀ (.inr rfl) (p.1.compare s q.1 v l (.inr rfl))
    rcases g with g|rfl
    · exact first g m₀
    exact y₀ (.inr rfl) (p.1.compare s q.1 v l (.inr rfl))
  exact first (w.down v (j₀.down o b₀.1)) m₀

#print axioms WordAt.reply
#print axioms WordAt.descend
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
