import OneYTruth.WeakTR.ChooseReply

/-! Simultaneous reflection on a grid. The new labels are below the paying point. Only the prices of the terminal requests must be frozen. -/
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

structure Reply (s : Source.Model true B) (d i c u : Obj A) (F G : Obj A → Obj A) : Prop where
  available : MapDef G
  bound : ∀ x, mem x d → mem (G x) c
  pins : ∀ x, mem x d → mem (F x) c → G x = F x
  order : ∀ x y, mem x d → mem y d → mem (F x) (F y) → mem (G x) (G y)
  inner : ∀ j x y, mem j d → mem x d → mem y d →
    (language s A).edge (F j) (F x) (F y) → (language s A).edge (G j) (G x) (G y)
  ends : ∀ j x, mem j d → mem x d → mem (F j) i →
    (language s A).edge (F j) (F x) u → (language s A).edge (F j) (G x) c

theorem simultaneous (o : IsOrd u) (m : mem w u) (v : (language s A).edge i c u)
    (k : Grid d) (a : Param c d) (b : Available c d)
    (p : MapDef F) (l : ∀ x, mem x d → mem (F x) w ∨ F x = w) :
    ∃ G, Reply s d i c u F G := by
  let M := language s A
  obtain ⟨cu,ic,_⟩ := (M.edge_eq s o i c).mp v
  have oc := member_ord o cu
  have h : WRel (M.incoming u) := fun j x => M.edge_def s j x (.const _ _)
  obtain ⟨t,ht,tk⟩ := terminals s (F:=F) (J:=M.incoming u) k b p h oc ic
  obtain ⟨f,hf,fk⟩ := pins s (F:=F) k b p
  obtain ⟨r,hr,rk⟩ := ordered s (F:=F) k b p
  obtain ⟨e,he,ek⟩ := interior s (J:=M.archive) (F:=F) k b p (M.archive_def s)
  obtain ⟨g,q,y⟩ := labels s (F:=F) p o m l
  have w₁ : OK s u i w d f r e t g := by
    refine ⟨q,?_,?_,?_,?_⟩
    · intro x a b
      obtain ⟨v,_,rfl⟩ := (fk _ _).mp b
      exact y x v
    · intro x z b
      obtain ⟨v,h,t⟩ := (rk _ _).mp b
      exact ⟨_,_,y _ v,y _ h,t⟩
    · intro j x z c
      obtain ⟨v,h,t,n⟩ := (ek _ _ _).mp c
      exact ⟨_,_,_,y _ v,y _ h,y _ t,n⟩
    intro j x c
    obtain ⟨a,_,m,_,l,e⟩ := (tk _ _).mp c
    exact ⟨l,_,y _ m,e⟩
  obtain ⟨z,g',zc,dg,fg,rg,eg,tg⟩ := reflect s o m v w₁ a hf hr he ht
  obtain ⟨G,wg,lk⟩ := choose s dg
  refine ⟨G,wg,?_,?_,?_,?_,?_⟩
  · intro x h
    exact ((lk _ h _).mpr rfl).1.elim (fun r => oc.1 _ zc _ r) (fun r => r.symm ▸ zc)
  · intro x h m
    exact (lk _ h _).mp (fg _ _ ((fk _ _).mpr ⟨h,m,rfl⟩))
  · intro x y a b t
    obtain ⟨_,_,k,h,l⟩ := rg _ _ ((rk _ _).mpr ⟨a,b,t⟩)
    rw [(lk _ a _).mp k,(lk _ b _).mp h]
    exact l
  · intro j x y a b t r
    obtain ⟨_,_,_,l,k,h,f⟩ := eg _ _ _ ((ek _ _ _).mpr ⟨a,b,t,r⟩)
    rw [(lk _ a _).mp l,(lk _ b _).mp k,(lk _ t _).mp h]
    exact f
  intro j x a b t r
  obtain ⟨_,_,l,q⟩ := tg _ _ ((tk _ _).mpr ⟨j,a,b,rfl,t,r⟩)
  rw [(lk _ b _).mp l]
  exact q

#print axioms simultaneous
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
