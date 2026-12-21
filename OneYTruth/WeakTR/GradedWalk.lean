import OneYTruth.WeakTR.Insertion

/-! A step may request a different spacing at every internal index. Record the clock and the current boundary in a single choice sequence. -/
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

variable {F G : N → Obj A} (c : Scale T op)
include c

def Run (op : Class₂ A) (F : N → Obj A) (x : Obj A) (G : N → Obj A) :=
  Indexed G ∧ G A.raw.zero = x ∧ ∀ i, IsOrd (G i) ∧ op (F i) (pair (G i) (G (A.raw.S i)))

def Tick (op : Class₂ A) (F : N → Obj A) (u v : Obj A) :=
  ∀ i x, u = pair (num A i) x → IsOrd x →
    ∃ y, v = pair (num A (A.raw.S i)) y ∧ op (F i) (pair x y)

theorem tick_def (f : Indexed F) : WRel (Tick op F) := by
  intro X Γ u v a b
  refine Defined.allN ?_
  intro Y Δ π m i h
  refine allObj s ?_
  intro Z Θ ρ n x r
  let w := (m.trans n).ground B
  refine (Defined.arithmetic s ((a.comp w).eq ((Expr.num A (n.num h)).pair r))).imp
    ((Defined.arithmetic s r.ordinal).imp (exObj s ?_))
  intro T Ξ σ k y t
  have e : Defined B Ξ (fun j => ∃ a, A.raw.S (i (ρ (σ j))) = a ∧
      v (π (ρ (σ j))) = pair (num A a) (y j)) := by
    refine Defined.exN ?_
    intro W Φ τ l a p
    let u := k.trans l
    exact (Defined.arithmetic s (SetTree.Def.succ A ((n.trans u).num h) p)).and
      (Defined.arithmetic s ((b.comp (((m.trans n).trans u).ground B)).eq
        ((Expr.num A p).pair (t.comp (l.ground B)))))
  have z : Defined B Ξ (fun j => ∃ q, F (i (ρ (σ j))) = q ∧ op q (pair (x (σ j)) (y j))) := by
    refine exObj s ?_
    intro W Φ τ l a p
    let u := k.trans l
    exact (graph s f ((n.trans u).num h) p).and
      (c.wide p ((r.comp (u.ground B)).pair (t.comp (l.ground B))))
  exact (e.and z).congr fun j =>
    ⟨fun ⟨⟨_,eq,g⟩,_,h,t⟩ => ⟨by simpa only [eq] using g,by simpa only [h] using t⟩,
      fun ⟨g,t⟩ => ⟨⟨_,rfl,g⟩,_,rfl,t⟩⟩

theorem ticking (d : ∀ i, mem (F i) T) (u : Obj A) : ∃ v, Tick op F u v := by
  by_cases h : ∃ i x, u = pair (num A i) x ∧ IsOrd x
  · obtain ⟨i,x,rfl,p⟩ := h
    obtain ⟨z,k⟩ := total s c (d i) x p
    refine ⟨pair (num A (A.raw.S i)) z,?_⟩
    intro j y e _
    obtain ⟨l,rfl⟩ := pair_split e
    obtain rfl := SetTree.injective A l
    exact ⟨z,rfl,k⟩
  exact ⟨u,fun i x e p => (h ⟨i,x,e,p⟩).elim⟩

#print axioms tick_def
end Spacing
end Countable
end Inner

end OneY.WeakTR.Source
