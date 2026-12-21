import OneYTruth.WeakTR.FiniteGrid

/-! Packing a definable partial map on a finite grid requires only its values to be available as parameters. In particular the graph is not frozen as a whole before reflection. -/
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

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Grid.pack (k : Grid d) (u : WRel J)
    (h : ∀ y, mem y d → ∀ z, J y z → Param i z)
    (un : ∀ y, mem y d → ∀ v w, J y v → J y w → v = w) :
    ∃ z, Param i z ∧ UnionFamily J d z := by
  obtain ⟨b,l,c⟩ := SetTree.closed i
  obtain ⟨z,_,p⟩ := k.empty (J:=J) c u
    (fun y a t v => h y a t v b c (fun _ r => c.trans _ l _ r)) un
  refine ⟨z,?_,p⟩
  intro a e r
  obtain ⟨f,g,q⟩ := k.empty (J:=J) e u (fun y a' t v => h y a' t v a e r) un
  have eq : f = z := SetTree.ext fun x => (q _).trans (p _).symm
  exact eq ▸ g

theorem Grid.subset (k : Grid d) (h : ∀ y, mem y d → Param i y)
    {P : Obj A → Prop} (u : Wide P) :
    ∃ z, Param i z ∧ ∀ v, mem v z ↔ mem v d ∧ P v := by
  let L y t := y = t ∧ P y
  have l : WRel L := fun a b => (Defined.arithmetic s (a.eq b)).and (u a)
  obtain ⟨z,c,q⟩ := k.pack (i:=i) (J:=L) l (fun y a _ v => v.1 ▸ h y a)
    (fun _ _ _ _ b t => b.1.symm.trans t.1)
  refine ⟨z,c,fun v => (q v).trans ?_⟩
  exact ⟨fun ⟨_,a,rfl,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨_,a,rfl,b⟩⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Cross.paired (c : Cross x y z) :
    mem (pair a b) z ↔ mem a x ∧ mem b y := by
  rw [c]
  constructor
  · rintro ⟨i,j,p,q,l⟩
    obtain ⟨rfl,rfl⟩ := pair_split l
    exact ⟨p,q⟩
  exact fun ⟨p,q⟩ => ⟨_,_,p,q,rfl⟩

def Available (i d : Obj A) := ∀ x, mem x d → Param i x

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Cross.available (c : Cross x y z) (p : Available i x) (q : Available i y) :
    Available i z := by
  intro t h
  obtain ⟨_,_,u,v,rfl⟩ := (c t).mp h
  exact (p _ u).pairing (q _ v)

theorem param_tbl (u : Grid x) (v : Grid y) (a : Available i x)
    (b : Available i y) (d : WRel J) :
    ∃ g, Param i g ∧ ∀ p q, read g p q ↔ mem p x ∧ mem q y ∧ J p q := by
  obtain ⟨z,c⟩ := cross s x y
  obtain ⟨r,h⟩ := Play.table s (J:=J) d x y
  obtain ⟨g,p,k⟩ := (u.cross s v c).subset s (c.available a b)
    (P:=fun t => mem t r) (fun l => Defined.arithmetic s (l.mem (.const _ _)))
  refine ⟨g,p,fun p q => ?_⟩
  unfold read
  rw [SetTree.entry_iff,k,c.paired,← SetTree.entry_iff,h]
  tauto

#print axioms param_tbl
end Local
end Countable
end Inner

end OneY.WeakTR.Source
