import OneYTruth.WeakTR.Routes

/-! A nonempty internal set of good positions has a member with no proper descendant in the set. A transitive counterexample produces a one-step counterexample by tracking routes. -/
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

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

theorem route_min (e : WRel J) (sub : ∀ x, mem x a → mem x d)
    (good : ∀ x, mem x a → ¬Bad J x)
    (p : ∃ x, mem x a) : ∃ x, mem x a ∧ ∀ y, mem y a → ¬Below J d y x := by
  by_contra h
  let P (x : Obj A) := mem x d ∧ ∃ y, mem y a ∧ Reach J d x y
  have w : Wide P := by
    intro X Γ x r
    refine (Defined.arithmetic s (r.mem (.const _ _))).and (exObj s ?_)
    intro Y Δ π m y t
    exact (Defined.arithmetic s (t.mem (.const _ _))).and
      (reach_def s (J:=J) e d (r.comp (m.ground B)) t)
  have q : Persists J P := by
    rintro x ⟨l,y,b,u⟩
    have k : ∃ y, mem y a ∧ Below J d y x := by
      rcases first s (J:=J) e l u with rfl|r
      · by_contra n
        exact h ⟨_,b,fun z m t => n ⟨z,m,t⟩⟩
      exact ⟨y,b,r⟩
    obtain ⟨z,k,v,r,g,t⟩ := k
    exact ⟨v,g,r,z,k,t⟩
  obtain ⟨x,b⟩ := p
  exact good x b (bad_of_persists s (J:=J) (S:=P) e w q ⟨sub _ b,x,b,fun _ l _ => l⟩)

theorem table (e : WRel J) (x y : Obj A) :
    ∃ r, ∀ a b, Graph.Entry (SetTree.V A) r a b ↔ mem a x ∧ mem b y ∧ J a b := by
  obtain ⟨t,p⟩ := SetTree.product_bound x y
  let P (z : Obj A) := ∃ a b, pair a b = z ∧ mem a x ∧ mem b y ∧ J a b
  have k : Wide P := by
    intro X Γ z h
    refine exObj s ?_
    intro Y Δ π m a l
    refine exObj s ?_
    intro Z Θ ρ n b v
    let c := l.comp (n.ground B)
    exact (Defined.arithmetic s ((c.pair v).eq (h.comp ((m.trans n).ground B)))).and
      ((Defined.arithmetic s (c.mem (.const _ x))).and
        ((Defined.arithmetic s (v.mem (.const _ y))).and (e c v)))
  obtain ⟨r,b⟩ := Wide.separate s (P:=P) k t
  refine ⟨r,fun a v => SetTree.entry_iff.trans ((b _).trans ?_)⟩
  constructor
  · rintro ⟨_,u,w,h,l⟩
    obtain ⟨rfl,rfl⟩ := pair_split h
    exact l
  exact fun h => ⟨p _ _ h.1 h.2.1,a,v,rfl,h⟩

theorem collapse (e : WRel J) (d : Obj A) :
    ∃ g y, (∀ x, mem x d → ¬Bad J x → ∃ a, mem a y ∧ Graph.Entry (SetTree.V A) g x a) ∧
      ∀ x a, mem x d → ¬Bad J x → Graph.Entry (SetTree.V A) g x a →
        ∀ v, mem v a ↔ ∃ z, mem z d ∧ ¬Bad J z ∧ Below J d z x ∧
          Graph.Entry (SetTree.V A) g z v := by
  obtain ⟨b,k⟩ := Wide.separate s (P:=fun x => ¬Bad J x) (fun t => (Bad.wide s (J:=J) e t).neg) d
  obtain ⟨r,n⟩ := table s (J:=Below J d) (below_def s (J:=J) e d) b b
  have m : SetRank.Min (SetTree.V A) b r := by
    intro a l p
    obtain ⟨x,u,v⟩ := route_min s (J:=J) (d:=d) (a:=a) e (fun z q => ((k _).mp (l _ q)).1)
      (fun z q => ((k _).mp (l _ q)).2) p
    exact ⟨x,u,fun z y w => v z y ((n _ _).mp w).2.2⟩
  obtain ⟨g,y,t,w⟩ := SetTree.collapse m
  refine ⟨g,y,fun x a u => t _ ((k _).mpr ⟨a,u⟩),?_⟩
  intro x a px gx l v
  refine (w _ _ l _).trans (exists_congr fun z => ?_)
  rw [n,k,k]
  exact ⟨fun ⟨⟨a,b⟩,⟨_,_,p⟩,v⟩ => ⟨a,b,p,v⟩,fun ⟨a,b,p,v⟩ =>
    ⟨⟨a,b⟩,⟨⟨a,b⟩,⟨px,gx⟩,p⟩,v⟩⟩

#print axioms collapse
end Play
end Countable
end Inner

end OneY.WeakTR.Source
