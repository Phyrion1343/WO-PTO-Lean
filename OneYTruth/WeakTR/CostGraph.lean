import OneYTruth.WeakTR.Preparation

/-! Represent a drawing by a single bounded graph over all positions up to and including its last position. -/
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
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

def arcs (e : Obj A) (i x y : Obj A) := read e i (pair x y)

def SuccSet (u d : Obj A) := ∀ z, mem z d ↔ Through z u

def Respects (d g w : Obj A) :=
  ∀ x y, mem x y → mem y d → ∃ a b, Label g w x a ∧ Label g w y b ∧ mem a b

def Cert (s : Source.Model true B) (e u w : Obj A) :=
  IsOrd w ∧ ∃ d g, SuccSet u d ∧ Total d g w ∧ Label g w u w ∧ Respects d g w ∧
    Internal (Rels s A) e g w

theorem Witness.cert (p : Position (arcs e) u) (a : Witness s (arcs e) u w) :
    Cert s e u w := by
  obtain ⟨F,r,rfl⟩ := a
  have l := p.ord
  obtain ⟨d,od,m⟩ := ordinal_next l
  have k : SuccSet u d := fun z =>
    ⟨m.2 z,fun p => p.elim (fun h => od.1 _ m.1 _ h) (fun h => h.symm ▸ m.1)⟩
  obtain ⟨v,t,b⟩ := ordinal_next r.1.ord
  obtain ⟨g,h,y⟩ := labels s (F:=F) (d:=d) r.1.defn t b.1
    (fun x j => r.1.mono ((k _).mp j) (.inr rfl))
  refine ⟨r.1.ord,d,g,k,h,y u m.1,?_,?_⟩
  · intro x z p q
    exact ⟨_,_,y _ (od.1 _ q _ p),y _ q,r.1.inc _ _ p ((k _).mp q)⟩
  intro i x z az
  have q := r.2 i x z az
  obtain ⟨ix,xz,zu⟩ := p.trace _ _ _ az
  have xu : Through x u := .inl (zu.down p.ord xz)
  exact ⟨_,_,_,y _ ((k _).mpr (ix.trans xu p.ord)),
    y _ ((k _).mpr xu),y _ ((k _).mpr zu),q⟩

theorem Cert.witness (p : Position (arcs e) u) (h : Cert s e u w) :
    Witness s (arcs e) u w := by
  obtain ⟨o,d,g,k,m,q,t,r⟩ := h
  obtain ⟨F,f,y⟩ := choose s m
  have l := (y u ((k u).mpr (.inr rfl)) w).mp q
  refine ⟨F,⟨⟨f,l.symm ▸ o,?_⟩,?_⟩,l⟩
  · intro x z a b
    obtain ⟨i,j,u₁,u₂,n⟩ := t _ _ a ((k z).mpr b)
    rw [(y _ ((k x).mpr (.inl (Through.down b p.ord a))) _).mp u₁,
        (y _ ((k z).mpr b) _).mp u₂]
    exact n
  intro i x z az
  obtain ⟨ix,xz,zu⟩ := p.trace _ _ _ az
  have xu : Through x u := .inl (zu.down p.ord xz)
  obtain ⟨i',x',z',b,c,t,e'⟩ := r _ _ _ az
  rw [(y _ ((k _).mpr (ix.trans xu p.ord)) _).mp b,
      (y _ ((k _).mpr xu) _).mp c,(y _ ((k _).mpr zu) _).mp t]
  exact e'

#print axioms Witness.cert
#print axioms Cert.witness
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
