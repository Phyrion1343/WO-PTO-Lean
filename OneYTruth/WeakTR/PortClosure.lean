import OneYTruth.WeakTR.Admission
import OneYTruth.WeakTR.Prices

/-! Sleeping Packets §2.2. Close the parameters of a locked game under bad continuations, then record all good states and the old catalogue in two sets. -/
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
variable {U V W : R} {u' v' w' : X → R} {n o : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-- The port interval includes its last position. The object at zero is never issued. -/
def InPort (i d : Obj A) := mem (num A A.raw.zero) i ∧ (mem i d ∨ i = d)

def CatalogueAt (J : Class₂ A) (d b i x : Obj A) :=
  InPort i d ∧ mem x b ∧ J i x

/-- `b` contains the actual objects of the closed scene. The entries of `good`
are whole states, prior to any history projection. -/
structure Frozen (K J : Class₂ A) (d b z good lib : Obj A) : Prop where
  closed : SetTree.Closed b
  numbers : mem (omega A) b
  top : mem d b
  ord : IsOrd z
  limit : Limit z
  coord : ∀ i, mem i z ↔ mem i b ∧ IsOrd i
  agrees : ∀ x, mem x b → (Bad K x ↔ Bad (within K b) x)
  states : ∀ x, mem x good ↔ mem x b ∧ ¬Bad (within K b) x
  entries : ∀ i x, Graph.Entry (SetTree.V A) lib i x ↔ CatalogueAt J d b i x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem parts (c : SetTree.Closed b) (p : mem (pair x y) b) : mem x b ∧ mem y b := by
  have u := c.trans _ p _ ((SetTree.mem_double _ _ _).mpr (.inr rfl))
  exact ⟨c.trans _ u _ ((SetTree.mem_double _ _ _).mpr (.inl rfl)),
    c.trans _ u _ ((SetTree.mem_double _ _ _).mpr (.inr rfl))⟩

theorem close (d p : Obj A) (k : WRel K) (h : WRel J) :
    ∃ b z good lib, mem p b ∧ Frozen K J d b z good lib := by
  obtain ⟨b,c,t,f⟩ := freeze s (J:=K) k (pair p (pair d (omega A)))
  obtain ⟨v,w⟩ := parts c t
  obtain ⟨l,o⟩ := parts c w
  obtain ⟨z,a,e,r⟩ := height s c
  obtain ⟨good,g⟩ := Wide.separate s (P:=fun x => ¬Bad K x)
    (fun u => (Bad.wide s (J:=K) k u).neg) b
  let E (i x : Obj A) := InPort i d ∧ J i x
  have u : WRel E := by
    intro X Γ i x m n
    exact ((Defined.arithmetic s ((Expr.const _ (num A A.raw.zero)).mem m)).and
      ((Defined.arithmetic s (m.mem (.const _ d))).or
        (Defined.arithmetic s (m.eq (.const _ d))))).and (h m n)
  obtain ⟨lib,j⟩ := table s (J:=E) u b b
  refine ⟨b,z,good,lib,v,c,o,l,a,e,r,f,fun x => (g x).trans ?_,fun i x => (j i x).trans ?_⟩
  · exact and_congr_right fun m => not_congr (f x m)
  constructor
  · exact fun ⟨_,m,q,t⟩ => ⟨q,m,t⟩
  rintro ⟨⟨u,h⟩,q,n⟩
  exact ⟨h.elim (fun t => c.trans _ l _ t) (fun t => t.symm ▸ l),q,⟨u,h⟩,n⟩

#print axioms close
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
