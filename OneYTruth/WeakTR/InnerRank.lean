import OneYTruth.WeakTR.InnerTest

/-! A rank in the constructible class works for every ambient subset. The field need not be all of omega and the relation need not be total. -/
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

open Reduct

def MinOn (D : (N → Prop) → Prop) (U : N → Prop) (q : N → N → Prop) :=
  ∀ p, D p → (∃ i, U i ∧ p i) → ∃ i, U i ∧ p i ∧ ∀ j, U j → p j → ¬q j i

theorem lift_rank {q : N → N → Prop} (x : Obj A) (a : L x) (r : Realized A q)
    (sub : ∀ z, mem z x → mem z (omega A))
    (m : MinOn (InnerSet A) (fun i => mem (num A i) x) q) :
    MinOn B.sets (fun i => mem (num A i) x) q := by
  obtain ⟨g,b,e⟩ := r
  have l : Relative.Collapse.Minimal x g := by
    intro t d h n
    obtain ⟨z,u⟩ := n
    obtain ⟨i,rfl⟩ := (numbers _ _).mp (sub _ (h _ u))
    obtain ⟨j,_,k,v⟩ := m (fun k => mem (num A k) t) ⟨_,d,fun _ => Iff.rfl⟩ ⟨i,h _ u,u⟩
    refine ⟨_,k,?_⟩
    intro z w
    obtain ⟨i,rfl⟩ := (numbers _ _).mp (sub _ (h _ w))
    exact fun y => v _ (h _ w) w ((e _ _).mp y)
  obtain ⟨f,t,_,_,s,o,w⟩ := Relative.Collapse.collapse a b l
  intro p d n
  obtain ⟨z,_,h⟩ := SetTree.real A d
  let Q (y : Obj A) := ∃ i, mem (num A i) x ∧ mem (num A i) z ∧
    Graph.Entry (V A) f (num A i) y
  have dp : SetTree.Property Q := by
    intro X Γ y u
    unfold Q
    apply SetTree.exN
    intro Y Δ π m i v
    have j := SetTree.Expr.num A v
    exact (j.mem (.const _ x)).and ((j.mem (.const _ z)).and
      ((SetTree.Expr.const _ f).entry j (u.comp m)))
  obtain ⟨u,hu⟩ := dp.separate t
  have enter (i) (a : mem (num A i) x) (b : p i) :
      ∃ y, mem y u ∧ Graph.Entry (V A) f (num A i) y := by
    obtain ⟨y,c,_⟩ := s.2 _ a
    exact ⟨y,(hu y).mpr ⟨(o _).mpr ⟨_,c⟩,i,a,(h i).mpr b,c⟩,c⟩
  obtain ⟨i,a',b'⟩ := n
  obtain ⟨y,k,_⟩ := enter i a' b'
  obtain ⟨v,d',least⟩ := SetTree.regular u ⟨_,k⟩
  obtain ⟨j,hj,mj,cj⟩ := ((hu _).mp d').2
  refine ⟨j,hj,(h j).mp mj,?_⟩
  intro a ha ma p
  obtain ⟨b,hb,mb⟩ := enter _ ha ma
  exact least b ((w _ _ cj _).mpr ⟨_,ha,(e _ _).mpr p,mb⟩) hb

theorem lift_min {q : N → N → Prop} (r : Realized A q)
    (m : Readback.Minima (InnerSet A) q) : Readback.Minima B.sets q := by
  have t : MinOn (InnerSet A) (fun i => mem (num A i) (omega A)) q := by
    rintro p d ⟨i,_,h⟩
    obtain ⟨j,l,v⟩ := m _ d ⟨_,h⟩
    exact ⟨_,full _ _,l,fun a _ b k => v a k b⟩
  rintro p d ⟨i,h⟩
  obtain ⟨j,_,u,v⟩ := lift_rank _ (omega_L A) r (fun _ h => h) t _ d ⟨i,full _ _,h⟩
  exact ⟨j,u,fun k e l => v k (full _ _) l e⟩

theorem lift_test [Nonempty N] [Nonempty R] [Nonempty O] {c}
    (s : Source.Model c B) (t : ℕ)
    (m : Readback.Minima (InnerSet A) (B.test t)) : Induct B.sets (B.test t) := by
  have u := lift_min (test_graph s A t) m
  intro p d k i
  by_contra n
  have b : B.sets (fun i => ¬p i) := A.model.closed d (Definable.predicate _ _).neg
  obtain ⟨j,l,e⟩ := u _ b ⟨i,n⟩
  exact l (k _ fun a r => Classical.byContradiction (e a r))

#print axioms lift_test
end Inner

end OneY.WeakTR.Source
