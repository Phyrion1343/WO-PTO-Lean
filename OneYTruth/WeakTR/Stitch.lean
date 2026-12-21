import OneYTruth.WeakTR.SeamReply

/-! Splice a response to the original suffix. The rightmost old label does not move. -/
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

open scoped Classical

noncomputable def stitch (u : Obj A) (F G P₀ : Obj A → Obj A) (z : Obj A) :=
  if mem z u then G z else F (P₀ z)

theorem stitch_def (u : Obj A) (a : MapDef F) (b : MapDef G) (r : MapDef P₀) :
    MapDef (stitch u F G P₀) := by
  intro X Γ x y p q
  have cond : Defined B Γ (fun i => mem (x i) u) :=
    Defined.arithmetic s (p.mem (.const _ _))
  have k : Defined B Γ (fun i => F (P₀ (x i)) = y i) := by
    refine use_map s (F:=P₀) r p (Q:=fun i z => F z = y i) ?_
    intro Y Δ π m z t
    exact a t (q.comp (m.ground B))
  refine ((cond.and (b p q)).or (cond.neg.and k)).congr ?_
  intro i
  by_cases l : mem (x i) u <;> simp only [stitch,l,if_true,if_false,true_and,
    not_true_eq_false,false_and,or_false,false_or,not_false_eq_true]

def Through (x y : Obj A) := mem x y ∨ x = y

structure Shift (c u v₀ : Obj A) (P₀ : Obj A → Obj A) : Prop where
  graph : MapDef P₀
  later : ¬mem v₀ u
  last : P₀ v₀ = u
  cut : P₀ u = c
  step : ∀ x y, ¬mem x u → mem x y → Through y v₀ → mem (P₀ x) (P₀ y)
  lo : ∀ x, ¬mem x u → Through x v₀ → Through c (P₀ x)
  hi : ∀ x, ¬mem x u → Through x v₀ → Through (P₀ x) u

structure Asc (F : Obj A → Obj A) (u : Obj A) : Prop where
  defn : MapDef F
  ord : IsOrd (F u)
  inc : Rising F u

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Asc.ordAt (r : Asc F u) (a : Through x u) : IsOrd (F x) := by
  rcases a with l|rfl
  · exact member_ord r.ord (r.inc _ _ l (.inr rfl))
  exact r.ord

theorem Asc.mono (r : Asc F u) (a : Through x y) (l : Through y u) :
    Through (F x) (F y) :=
  a.imp (fun t => r.inc _ _ t l) (congrArg F)

theorem Through.down (h : Through y z) (o : IsOrd z) (p : mem x y) : mem x z :=
  h.elim (fun m => o.1 _ m _ p) (fun m => m ▸ p)

theorem Through.trans (h : Through x y) (l : Through y z) (o : IsOrd z) :
    Through x z :=
  h.elim (fun m => .inl (l.down o m)) (fun m => m.symm ▸ l)

theorem Shift.endAt (a : Shift c u v₀ P₀) :
    stitch u F G P₀ v₀ = F u := by rw [stitch,if_neg a.later,a.last]
end

theorem Shift.stitched (a : Shift c u v₀ P₀) (h : Asc F u)
    (k : Reply s u i (F c) (F u) F G) (l : IsOrd u) :
    Asc (stitch u F G P₀) v₀ := by
  refine ⟨stitch_def s u h.defn k.available a.graph,by rw [a.endAt]; exact h.ord,?_⟩
  intro x y xy yv
  unfold stitch
  by_cases m : mem y u
  · have xu : mem x u := l.1 _ m _ xy
    rw [if_pos m,if_pos xu]
    exact k.order _ _ xu m (h.inc _ _ xy (.inl m))
  rw [if_neg m]
  have yu := a.hi _ m yv
  split
  · next t => exact (h.mono (a.lo _ m yv) yu).down (h.ordAt yu) (k.bound _ t)
  next t => exact h.inc _ _ (a.step _ _ t xy yv) yu

#print axioms Shift.stitched
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
