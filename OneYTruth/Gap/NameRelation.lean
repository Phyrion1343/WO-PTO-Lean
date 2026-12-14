import OneYTruth.Gap.NamePrefix

/-! # Three-place bounded formulas give set-sized comparison charts -/
namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History
variable {U X : Type} {V : ℕ → U → U → Prop}
  {Γ : Set (X → U)} {a b c d e f g i j l o p r s t v w x y z : U} {mul : Bool}


def Small₃ (V : ℕ → U → U → Prop) (R : U → U → U → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {f g h : X → U}, Term Γ f → Term Γ g → Term Γ h →
    Def V Γ (fun t => R (f t) (g t) (h t))

structure Operation (V : ℕ → U → U → Prop) (mul : Bool) (a b c : U)
    (R : U → U → U → Prop) : Prop where
  small : Small₃ V R
  clean : ∀ i j r, R i j r → Thin.Index.Point V mul a b i j ∧ Mem V r c
  total : ∀ i j, Thin.Index.Point V mul a b i j → ∃ r, R i j r
  onto : ∀ r, Mem V r c → ∃ i j, R i j r
  cmp : ∀ i j r, R i j r → ∀ t u s, R t u s →
    (r = s ↔ i = t ∧ j = u) ∧ (Mem V r s ↔ Thin.Index.Before V i j t u)

namespace Operation
variable {R : U → U → U → Prop}
def code (V : ℕ → U → U → Prop) (R : U → U → U → Prop) (p r : U) :=
  ∃ i j, Graph.Pair V p i j ∧ R i j r

theorem row (H : HeadData V) (h : Draws V g (code V R)) (i j r : U) :
    Thin.Index.Row V g i j r ↔ R i j r := by
  constructor
  · rintro ⟨z,m,p,q,k⟩
    obtain ⟨x,y,t,u⟩ := (h.entry H p r).mp ⟨_,m,k⟩
    obtain ⟨rfl,rfl⟩ := q.injective t
    exact u
  intro t
  obtain ⟨p,q⟩ := pair_exists H i j
  obtain ⟨z,m,k⟩ := (h.entry H p r).mpr ⟨_,_,q,t⟩
  exact ⟨z,m,p,q,k⟩

theorem iso (A : Operation V mul a b c R) (H : HeadData V) (h : Draws V g (code V R)) :
    Thin.Index.Iso V mul a b c := by
  refine ⟨g,?_,?_,?_,?_⟩
  · intro z m
    obtain ⟨p,r,t,i,j,q,l⟩ := (h _).mp m
    exact ⟨i,j,r,(A.clean _ _ _ l).1,(A.clean _ _ _ l).2,p,q,t⟩
  · intro i j p
    obtain ⟨r,k⟩ := A.total i j p
    exact ⟨r,(row H h _ _ _).mpr k⟩
  · intro r m
    obtain ⟨i,j,t⟩ := A.onto _ m
    exact ⟨i,j,(row H h _ _ _).mpr t⟩
  exact fun i j r k t u s l =>
    A.cmp _ _ _ ((row H h _ _ _).mp k) _ _ _ ((row H h _ _ _).mp l)

theorem defined (A : Operation V mul a b c R) (H : HeadData V) : Small₂ V (code V R) := by
  intro X Γ f g p q
  obtain ⟨s,t,h⟩ := point_bounds H mul a b
  have d := PacketTower.exists_mem (Term.const s) (PacketTower.exists_mem (Term.const t)
    ((PacketTower.pair ((p.fst id).fst id) ((Term.snd _ _).fst id) (Term.snd _ _)).and
      (A.small ((Term.snd _ _).fst id) (Term.snd _ _) ((q.fst id).fst id))))
  refine d.congr ?_
  intro x
  constructor
  · rintro ⟨i,_,j,_,t⟩
    exact ⟨i,j,t⟩
  rintro ⟨i,j,t,l⟩
  obtain ⟨u,v⟩ := h _ _ (A.clean _ _ _ l).1
  exact ⟨i,u,j,v,t,l⟩

end Operation
end OmegaY.PTO.Gap.Thin.HeadClock

namespace OmegaY.PTO.Gap.Thin.HeadClock
open Reduct BoundedDef Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical
attribute [local instance] indexOrder
variable {U X Y F J N Z : Type} {V : ℕ → U → U → Prop}
  {H : HeadData V} {k : ℕ}
  {S : Names.System (Index H k) Y}
  {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
  {Δ : Set (Z → U)}
namespace Model
variable (M : Model H k S P)

variable {a b c : S.Obj} {mul : Bool} {R : S.Obj → S.Obj → S.Obj → Prop}
include M

theorem realize (A : Operation P mul a b c R) (oa : Head.Ord P a)
    (ob : Head.Ord P b) (oc : Head.Ord P c) : Thin.Index.Op P mul a b c := by
  obtain ⟨l,r,t⟩ := point_bounds M.head mul a b
  obtain ⟨g,p⟩ := M.plot (point_small M.head) t
  obtain ⟨f,h⟩ := M.plot (a := g) (b := c) (A.defined M.head) (by
    rintro z y ⟨i,j,t,r⟩
    have u := A.clean i j y r
    exact ⟨(p z).mpr ⟨i,j,t,u.1⟩,u.2⟩)
  exact ⟨oa,ob,oc,A.iso M.head h⟩

#print axioms realize
end Model
end OmegaY.PTO.Gap.Thin.HeadClock
