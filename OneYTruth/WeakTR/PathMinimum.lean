import OneYTruth.WeakTR.ChargedPath

/-! On every tail of an internally coded path, any primitive recursive observer attains its minimum. The tail index need not be standard. -/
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

open Script.Internal
variable {L : N → N} {g : ℕ → ℕ}

theorem observer (d : Indexed (fun i => num A (L i))) (a : Fn B g) :
    Indexed (fun i => num A (a.app (L i))) := by
  apply of_graph s
  intro X Γ i x h k
  have v : Defined B Γ (fun t => ∃ j, num A (L (i t)) = num A j ∧
      ∃ l, a.app j = l ∧ num A l = x t) := by
    refine Defined.exN ?_
    intro Y Δ π m j c
    refine (graph s d (m.num h) (Expr.num A c)).and (Defined.exN ?_)
    intro Z Θ ρ n l f
    exact (a.defines (n.num c) f).and
      (Defined.arithmetic s ((Expr.num A f).eq (k.comp ((m.trans n).ground B))))
  refine v.congr ?_
  intro t
  constructor
  · rintro ⟨j,q,l,rfl,e⟩
    obtain rfl := SetTree.injective A q
    exact e
  exact fun q => ⟨_,rfl,_,rfl,q⟩

def From (A : Numbers B) (i j : N) := mem (num A i) (num A j) ∨ i = j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem From.next {m n : N} (k : From A m n) : From A m (A.raw.S n) :=
  .inl ((SetTree.successor A n _).mpr (k.imp_right (congrArg (num A))))

theorem path_min (d : Indexed F) (o : ∀ i, SetTree.Build.Ord (F i)) (t : N) :
    ∃ i, From A t i ∧ ∀ j, From A t j → ¬mem (F j) (F i) := by
  let P (x : Obj A) := ∃ i, From A t i ∧ F i = x
  have p : Wide P := by
    intro X Γ x h
    refine Defined.exN ?_
    intro Y Δ π m i k
    exact ((Defined.arithmetic s ((Expr.const _ (num A t)).mem (Expr.num A k))).or
      (Defined.eqN s (Term.const t) k)).and (graph s d k (h.comp (m.ground B)))
  obtain ⟨x,_,⟨i,l,rfl⟩,q⟩ := Wide.minimal s (P:=P) p ⟨F t,o t,t,.inr rfl,rfl⟩
  exact ⟨i,l,fun j m b => q _ b ⟨j,m,rfl⟩⟩

#print axioms observer
#print axioms path_min
end Play
end Countable
end Inner

end OneY.WeakTR.Source
