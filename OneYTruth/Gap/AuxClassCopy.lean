import OneYTruth.Gap.AuxPlacement
import OneYTruth.Gap.AuxClassHead

/-! Carry the placement all the way through a change of the old
carrier. No new arithmetic tests have to be assumed on the quotient. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

open Thin Reduct
open SetTree (Obj Expr)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : SetTree.Arithmetic B.test B.sets}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y}
variable {W : Type} {T : ℕ → W → W → Prop} {G : HeadData T}

def Copy.move (c : Copy H B A) (e : Old V ≃ Old T)
    (m : ∀ x y, Mem (part V) x y ↔ Mem (part T) (e x) (e y))
    (w : e (NatPlus.wObj H) = NatPlus.wObj G) : Copy G B A where
  j := c.j ∘ e.symm
  injective := c.injective.comp e.symm.injective
  faithful x y := by
    simp only [comp_apply,c.faithful,m,e.apply_symm_apply]
  down z y l := by
    obtain ⟨x,k⟩ := c.down z (e.symm y) l
    exact ⟨e x,by simp [k]⟩
  omega := by rw [comp_apply,← w,e.symm_apply_apply,c.omega]
  range := by rw [e.symm.surjective.range_comp]; exact c.range

namespace Tower.HeadClass
variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)

variable (L : HeadClass B A)
noncomputable def inside : Copy (L.head h) B A where
  j x := ((L.copy (L.height h)).symm x).val
  injective := Subtype.val_injective.comp (L.copy _).symm.injective
  faithful x y := by
    have t := L.faithful (L.height h) ((L.copy _).symm x) ((L.copy _).symm y)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at t
    exact t
  down z y l := by
    let b := (L.copy (L.height h)).symm y
    let a : Subtype L.M := ⟨z,L.trans b.val b.property z l⟩
    exact ⟨L.copy _ a,by simp [a]⟩
  omega := by
    let w : Subtype L.M := ⟨_,L.omega⟩
    have e : (L.copy (L.height h)).symm (NatPlus.wObj (L.head h)) = w :=
      (L.copy _).symm_apply_eq.mpr rfl
    rw [e]
  range := by
    have e : Set.range (fun x => ((L.copy (L.height h)).symm x).val) = {x | L.M x} := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩
        exact ((L.copy _).symm z).property
      intro p
      exact ⟨L.copy _ ⟨x,p⟩,by simp⟩
    rw [e]
    intro X Γ f v
    exact L.formula v

theorem placed (e : Old (L.rel h) ≃ Old T)
    (m : ∀ x y, Mem (part (L.rel h)) x y ↔ Mem (part T) (e x) (e y))
    (w : (e (NatPlus.wObj (L.head h))).val = G.omega) :
    Nonempty (RankTransfer.Placement G B.test B.sets) :=
  ⟨((L.inside h).move (G:=G) e m (Subtype.ext w)).placement h⟩

#print axioms placed
end Tower.HeadClass
end OmegaY.PTO.Gap.Aux
