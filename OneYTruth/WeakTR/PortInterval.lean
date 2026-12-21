import OneYTruth.WeakTR.PortRegister

/-! Actual interval order types for private slices in §3.1. Intervals are left-open and right-closed, including a limit right endpoint. -/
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

namespace Lengths
variable {a' b' c' i' j' k' t' g' d' : Obj A} {α β γ δ : X → Obj A}

def Le (x y : Obj A) := mem x y ∨ x = y
def Span (a b x : Obj A) := mem a x ∧ Le x b
def Cuts (a b d : Obj A) := ∀ i, mem i d ↔ Span a b i
def Length (a b t : Obj A) :=
  ∃ d g, Cuts a b d ∧ Positions d mem g t

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Le.down (p : Le x y) (o : IsOrd y) (q : mem z x) : mem z y :=
  p.elim (fun r => o.1 _ r _ q) (fun r => r ▸ q)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Le.up (p : Le x y) (o : IsOrd z) (q : mem y z) : mem x z :=
  p.elim (fun r => o.1 _ q _ r) (fun r => r.symm ▸ q)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Le.ord (p : Le x y) (o : IsOrd y) : IsOrd x :=
  p.elim (member_ord o) (fun r => r.symm ▸ o)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Le.chain (p : Le x y) (q : Le y z) (o : IsOrd z) : Le x z :=
  p.elim (fun l => .inl (q.down o l)) (fun r => r.symm ▸ q)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Le.same (p : Le x y) (q : Le y x) (o : IsOrd y) : x = y := by
  rcases p with u|rfl
  · exact (SetTree.irrefl _ (q.up o u)).elim
  rfl

theorem cuts (a : Obj A) (o : IsOrd b) : ∃ d, Cuts a b d := by
  obtain ⟨e,h,t⟩ := ordinal_next o
  have l : Wide (fun x => mem a x) := fun x => Defined.arithmetic s ((Expr.const _ a).mem x)
  obtain ⟨d,u⟩ := Wide.separate s (P:=fun x => mem a x) l e
  exact ⟨d,fun i => (u _).trans (((and_congr_left' (before_mem t h i))).trans and_comm)⟩

omit [Nonempty N] [Nonempty R] in
theorem ordered (o : IsOrd b) (p : Cuts a b d) : Ordered d mem := by
  have ord (i) (l : mem i d) := ((p _).mp l).2.ord o
  refine ⟨fun x y => Defined.arithmetic s (x.mem y),fun _ _ => SetTree.irrefl _,
    fun _ _ u v => SetTree.Build.compare _ _ (ord _ u) (ord _ v),
    fun _ _ _ _ _ w i j => (ord _ w).1 _ j _ i,?_⟩
  intro u _ l
  obtain ⟨i,h,k⟩ := SetTree.regular u l
  exact ⟨i,h,fun j r t => k _ t r⟩

theorem length (a : Obj A) (o : IsOrd b) : ∃ t, Length a b t := by
  obtain ⟨d,l⟩ := cuts s a o
  obtain ⟨g,t,h⟩ := (ordered s o l).positions s
  exact ⟨_,d,g,l,h⟩

omit [Nonempty N] [Nonempty R] in
theorem Length.ord (r : Length a b t) (o : IsOrd b) : IsOrd t := by
  obtain ⟨_,_,u,k⟩ := r
  exact k.ordinal (ordered s o u)
#print axioms length
end Lengths
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
