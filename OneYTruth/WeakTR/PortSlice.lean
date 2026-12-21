import OneYTruth.WeakTR.PortArchive

/-! Old-name queries use the effective interval, including after previous calls and real overwrites. A reply's arity is m and belongs strictly below the actual J. -/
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

variable {lib good scene top key out u₀ v₀ : Obj A} {σ₀ σ₁ σ₂ σ₃ : X → Obj A}

/-- The old-name fragment on the host. The start m may be greater than
the original d, and the endpoint j may be smaller than the old e. -/
def Slice (d r e m v j : Obj A) :=
  Le d m ∧ mem m j ∧ Le j e ∧ Clip r m j v

def Returned (b good lib r e out : Obj A) :=
  (e = b ∧ ∃ y, mem y good ∧ out = replyA r y) ∨
    (∃ x, lookup lib e x ∧ out = replyB r e x)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Clip.valid (u : Clip r m j v) (p : Le m j) : Le m v ∧ Le v j := by
  rcases u with ⟨_,rfl⟩|⟨x,y,rfl⟩|⟨_,rfl⟩
  · exact ⟨.inr rfl,p⟩
  · exact ⟨x,y⟩
  exact ⟨p,.inr rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slice.word (w : WordAt b d r e) (u : Slice d r e m v j) : WordAt b m v j := by
  obtain ⟨l,q,f,t⟩ := u
  obtain ⟨x,y⟩ := t.valid (.inl q)
  exact ⟨w.1,l.down (member_ord (f.ord w.right) q) w.2.1,x,y,f.chain w.2.2.2.2 w.1⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Slice.trans (u : Slice d r e m v j) (h : Slice m v j m' r' j')
    (o : IsOrd e) (or₀ : IsOrd r) : Slice d r e m' r' j' := by
  obtain ⟨a,p,q,w⟩ := u
  obtain ⟨f,t,g,y⟩ := h
  have z := q.ord o
  have x := g.ord z
  have k := member_ord x t
  refine ⟨a.chain f k,t,g.chain q o,?_⟩
  rcases w with ⟨l,rfl⟩|⟨_,_,e₀⟩|⟨l,e₀⟩
  · rcases y with ⟨_,u⟩|⟨h,_,u⟩|⟨h,u⟩
    · exact .inl ⟨l.chain f k,u⟩
    · exact .inl ⟨l.chain f k,u.trans (f.same h k)⟩
    exact (SetTree.irrefl _ ((h.chain f k).down k t)).elim
  · rw [e₀] at y
    exact y
  rw [e₀] at y
  have a' := g.chain l or₀
  rcases y with ⟨u,_⟩|⟨_,p,u⟩|⟨_,u⟩
  · exact (SetTree.irrefl _ ((g.chain u k).down k t)).elim
  · exact .inr (.inr ⟨a',u.trans (p.same g x)⟩)
  exact .inr (.inr ⟨a',u⟩)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem decode (l : Archive b good lib t) (w : WordAt b d r e)
    (u : Slice d r e m v j) (a : lookup t (triple m v j) out) :
    ∃ r' e', Answer b d r e m r' e' ∧ Returned b good lib r' e' out := by
  obtain ⟨_,_,q⟩ := query_iff.mp ((l.exact _ _).mp a)
  obtain ⟨d₀,m₀,j₀,h⟩ := u
  rcases q with ⟨x,k,p,y,f,g,c,i,e₀⟩|⟨x,r',k,y,f,g,c,i,e₀⟩
  · have z : mem r j := by
      rcases h with ⟨z,_⟩|⟨_,_,z⟩|⟨_,z⟩
      · exact z.up (j₀.ord w.right) m₀
      · exact z ▸ x
      exact (SetTree.irrefl _ (z ▸ x)).elim
    refine ⟨p,k,⟨d₀,j,m₀,j₀,.inl ⟨z,f,g,?_⟩⟩,.inr ⟨y,i,e₀⟩⟩
    rcases f with f|f
    · exact (Slice.trans (show Slice d r e m v j from ⟨d₀,m₀,j₀,h⟩)
        (show Slice m v j m p k from ⟨.inr rfl,f,.inl g,c⟩) w.right w.pivot).2.2.2
    subst k
    obtain ⟨y,l⟩ := c.valid (.inr rfl)
    have e := l.same y (member_ord (j₀.ord w.right) m₀)
    rcases SetTree.Build.compare _ _ w.pivot (member_ord (j₀.ord w.right) m₀) with t|rfl|t
    · exact .inl ⟨.inl t,e⟩
    · exact .inl ⟨.inr rfl,e⟩
    exact .inr (.inr ⟨.inl t,e⟩)
  have h' : Le j r := (h.exact w.pivot ⟨m₀,.inr rfl⟩).mp (.inr x.symm)
  exact ⟨r',b,⟨d₀,j,m₀,j₀,.inr ⟨h',rfl,k,c,g,f⟩⟩,.inl ⟨rfl,y,i,e₀⟩⟩

#print axioms Slice.trans
#print axioms decode
end Seal
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
