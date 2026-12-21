import OneYTruth.WeakTR.GradedWalk

/-! Iteration with variable grades. Replacing one final step by any internally finite sequence of strictly cheaper steps strictly lowers the endpoint. -/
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

namespace Spacing
variable {D T U' : Obj A} {op : Class₂ A}

variable {F G H : N → Obj A} (c : Scale T op)

theorem decode (h : Indexed H)
    (t : ∀ i, ∃ x, H i = pair (num A i) x ∧ IsOrd x) :
    ∃ G, Indexed G ∧ ∀ i, H i = pair (num A i) (G i) ∧ IsOrd (G i) := by
  choose G g using t
  refine ⟨G, of_graph s ?_,g⟩
  intro X Γ i x a b
  exact (graph s h a ((Expr.num A a).pair b)).congr fun u => by
    dsimp only
    rw [(g _).1]
    exact ⟨fun e => (pair_split e).2,fun e => congrArg _ e⟩

include c
theorem walk (f : Indexed F) (d : ∀ i, mem (F i) T) (u : IsOrd x) :
    ∃ G, Run op F x G := by
  obtain ⟨H,g,z,h⟩ := dep s (J:=Tick op F) (tick_def s c f) (ticking s c d)
    (pair (num A A.raw.zero) x)
  have t : ∀ i, ∃ y, H i = pair (num A i) y ∧ IsOrd y := by
    refine numInd s A ?_ ⟨x,z,u⟩ ?_
    · refine exObj s ?_
      intro Y Δ π m y k
      have r := m.num (show Term (one N R O).num id from .inl rfl)
      exact (graph s g r ((Expr.num A r).pair k)).and (Defined.arithmetic s k.ordinal)
    rintro i ⟨y,e,k⟩
    obtain ⟨a,l,b⟩ := h i i y e k
    exact ⟨a,l,((c.eq _ (d i) _ _).mp b).1⟩
  obtain ⟨G,v,w⟩ := decode s g t
  refine ⟨G,v,(pair_split ((w _).1.symm.trans z)).2,fun i => ⟨(w i).2,?_⟩⟩
  obtain ⟨y,a,k⟩ := h i i _ (w i).1 (w i).2
  exact (pair_split (a.symm.trans (w _).1)).2 ▸ k

theorem Run.bounded (r : Run op F x G) (h : mem i T)
    (k : op i (pair x z)) (d : ∀ m, mem (F m) i) :
    ∀ n, mem (G n) z ∧ op i (pair (G n) z) := by
  let Q (y : Obj A) := mem y z ∧ op i (pair y z)
  have q : Wide Q := by
    intro X Γ y a
    exact (Defined.arithmetic s (a.mem (.const _ z))).and
      (c.wide (.const _ i) (a.pair (.const _ z)))
  refine along s (Q:=Q) r.1 q ?_ ?_
  · rw [r.2.1]
    exact ⟨((c.eq _ h _ _).mp k).2.1,k⟩
  intro n a
  exact absorb c h (d n) a.2 (r.2.2 n).2

#print axioms walk
#print axioms Run.bounded
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
