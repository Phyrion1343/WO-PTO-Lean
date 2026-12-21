import OneYTruth.WeakTR.OuterColumn

/-! Take a single witness-closed domain for all the requests of the fixed column. The bound on the price is selected before the domain. -/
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

namespace Language
variable (M : Language A) {H E : X → Class₂ A} {v₁ v₂ v₃ : X → Obj A} {c u k w : Obj A}

def witness (K : Class₂ A) (z w : Obj A) :=
  ∃ q p, z = pair q p ∧ IsOrd w ∧ M.check M.archive K q p w

theorem witness_def (k : WRel K) : WRel (M.witness K) := by
  intro X Γ z w h u
  refine exObj s ?_
  intro Y Δ π m i t
  refine exObj s ?_
  intro Z Θ ρ n y l
  let g := (m.trans n).ground B
  let c := t.comp (n.ground B)
  let b := u.comp g
  exact (Defined.arithmetic s ((h.comp g).eq (c.pair l))).and
    ((Defined.arithmetic s b.ordinal).and
      (M.low (J:=fun _ => M.archive) (K:=fun _ => K) (fun _ a b => M.archive_def s a b)
        (fun _ a b => k a b) c l b))

variable {M} (C : M.Column d K)
include C

theorem Column.close (o : IsOrd a) (p : mem d a) :
    ∃ x, IsOrd x ∧ mem a x ∧ ∀ i, mem i d → ∀ v, Param x v → M.ask K i v →
      ∃ w, mem w x ∧ M.check M.archive K i v w := by
  obtain ⟨b,c,l,k⟩ := hull s (J:=M.witness K) (M.witness_def s (K:=K) C.wide) a
  obtain ⟨x,u,_,q⟩ := height s c
  have m : mem a x := (q a).mpr ⟨l,o⟩
  refine ⟨x,u,m,?_⟩
  rintro i h v j ⟨w,r,t⟩
  have y : mem (pair i v) b := c.pair (c.trans _ (c.trans _ l _ p) _ h)
    (j b c (fun z e => ((q z).mp e).1))
  obtain ⟨w',l',i',v',e,h',z⟩ := k _ y ⟨w,i,v,rfl,r,t⟩
  obtain ⟨rfl,rfl⟩ := pair_split e
  exact ⟨_,(q _).mpr ⟨l',h'⟩,z⟩

theorem Column.compare (v : mem i d) (u : K i x) (r : K i y) (l : mem x y) :
    M.edge i x y := by
  have ou := (C.eq v x).mp u
  have ov := (C.eq v y).mp r
  refine M.of_aligns s ov.1 l ou.2.1 ?_
  intro j b p t
  have z : mem j d ∧ K j x ∧ K j y := by
    rcases b with h|rfl
    · exact ⟨C.ord.1 _ v _ h,ou.2.2.1 _ h,ov.2.2.1 _ h⟩
    exact ⟨v,u,r⟩
  exact (((C.eq z.1 y).mp z.2.2).2.2.2 _ (t.up ov.1 l)).symm.trans
    (((C.eq z.1 x).mp z.2.1).2.2.2 _ t)

#print axioms Column.close
#print axioms Column.compare
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
