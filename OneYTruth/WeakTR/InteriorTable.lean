import OneYTruth.WeakTR.FrozenPairs

/-! Internal edges are requested by indices for all three arguments. Only indices are frozen. The price and both endpoints travel with the answer. -/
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

def Triple (J : Class₂ A) (F : Obj A → Obj A) (i z : Obj A) :=
  ∃ x y, pair x y = z ∧ J (F y) (pair (F i) (F x))

theorem triple_def (p : WRel J) (v : MapDef F) : WRel (Triple J F) := by
  intro X Γ i z a b
  refine exObj s ?_
  intro Y Δ π m x k
  refine exObj s ?_
  intro Z Θ ρ n y l
  let h := k.comp (n.ground B)
  let g := (m.trans n).ground B
  refine (Defined.arithmetic s ((h.pair l).eq (b.comp g))).and ?_
  refine use_map s (F:=F) v l (Q:=fun j u => J u (pair (F (i (π (ρ j)))) (F (x (ρ j))))) ?_
  intro T Ξ σ r w t
  let f := r.ground B
  refine use_map s (F:=F) v ((a.comp g).comp f)
    (Q:=fun j u => J (w j) (pair u (F (x (ρ (σ j)))))) ?_
  intro V Ψ τ q u j
  let d := q.ground B
  refine use_map s (F:=F) v ((h.comp f).comp d)
    (Q:=fun i y => J (w (τ i)) (pair (u i) y)) ?_
  intro W Ω μ o e k
  exact p (t.comp ((q.trans o).ground B)) ((j.comp (o.ground B)).pair k)

theorem interior (u : Grid d) (h : Available c d) (v : MapDef F) (p : WRel J) :
    ∃ e, Param c e ∧ ∀ i x y, read e i (pair x y) ↔ mem i d ∧ mem x d ∧ mem y d ∧
      J (F y) (pair (F i) (F x)) := by
  obtain ⟨r,t⟩ := cross s d d
  obtain ⟨e,l,w⟩ := param_tbl s (J:=Triple J F) u (u.cross s u t) h (t.available h h)
    (triple_def s (J:=J) (F:=F) p v)
  refine ⟨e,l,fun i x y => ?_⟩
  rw [w,t.paired,and_assoc]
  constructor
  · rintro ⟨a,b,k,x',y',f,g⟩
    obtain ⟨rfl,rfl⟩ := pair_split f
    exact ⟨a,b,k,g⟩
  exact fun ⟨a,b,k,g⟩ => ⟨a,b,k,_,_,rfl,g⟩

theorem ordered (u : Grid d) (h : Available c d) (v : MapDef F) :
    ∃ r, Param c r ∧ ∀ x y, read r x y ↔ mem x d ∧ mem y d ∧ mem (F x) (F y) := by
  refine param_tbl s (J:=fun x y => mem (F x) (F y)) u u h h ?_
  intro X Γ x y i j
  refine use_map s (F:=F) v i (Q:=fun k t => mem t (F (y k))) ?_
  intro Y Δ π m a k
  refine use_map s (F:=F) v (j.comp (m.ground B)) (Q:=fun k t => mem (a k) t) ?_
  intro Z Θ ρ n b l
  exact Defined.arithmetic s ((k.comp (n.ground B)).mem l)

#print axioms interior
#print axioms ordered
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
