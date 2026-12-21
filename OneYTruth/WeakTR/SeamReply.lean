import OneYTruth.WeakTR.CutReply

/-! A reflected incoming edge at a strictly smaller price can continue along a retained outgoing edge. -/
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

variable {m : Obj A}

theorem Reply.cross (h : Reply s d i c u F G)
    (hd : mem a d) (hx : mem x d) (h₁ : mem (F a) i)
    (h₂ : mem (F a) c) (t : (language s A).edge (F a) (F x) u) :
    (language s A).edge (G a) (G x) c := by
  rw [h.pins _ hd h₂]
  exact h.ends _ _ hd hx h₁ t

theorem Reply.seam (h : Reply s d i c u F G)
    (hd : mem a d) (hx : mem x d) (h₁ : mem (F a) i)
    (h₂ : mem (F a) c) (t : (language s A).edge (F a) (F x) u)
    (o : IsOrd y) (b : y = c ∨ ∃ j, (language s A).edge j c y ∧
      (mem (G a) j ∨ G a = j)) :
    (language s A).edge (G a) (G x) y := by
  have l := h.cross s hd hx h₁ h₂ t
  rcases b with rfl|⟨_,e,k⟩
  · exact l
  exact (language s A).chain s o l (weaken s o e k)

/-- The cap is strict at the seam even when the paid price equals the
    label of the paying point. -/
theorem Reply.afford (h : Reply s d i c u F G)
    (o : IsOrd u) (v : (language s A).edge i c u)
    (hd : mem a d) (hx : mem x d) (h₁ : mem (F a) i)
    (t : (language s A).edge (F a) (F x) u) :
    (language s A).edge (G a) (G x) c := by
  obtain ⟨l,r,_⟩ := ((language s A).edge_eq s o _ _).mp v
  exact h.cross s hd hx h₁ (r.elim (fun p => (member_ord o l).1 _ p _ h₁)
    (fun p => p ▸ h₁)) t

#print axioms Reply.seam
#print axioms Reply.afford
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
