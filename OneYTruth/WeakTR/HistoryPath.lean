import OneYTruth.WeakTR.NativePath
import OneYTruth.WeakTR.Simulates
import OneYTruth.WeakTR.HistorySteps

/-! Every internal bad path can be tracked by valid history indices. Only the graph of the current state is needed. -/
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
def HistoryMove (A : Numbers B) (m : ℕ) (x y : Obj A) :=
  ∃ i j, num A i = x ∧ num A j = y ∧ B.test (stepIndex m) i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem history_eq (A : Numbers B) (m : ℕ) (i j : N) :
    HistoryMove A m (num A i) (num A j) ↔ B.test (stepIndex m) i j := by
  constructor
  · rintro ⟨a,b,l,r,t⟩
    obtain rfl := SetTree.injective A l
    obtain rfl := SetTree.injective A r
    exact t
  exact fun t => ⟨_,_,rfl,rfl,t⟩

theorem history_def (A : Numbers B) (m : ℕ) : WRel (HistoryMove A m) := by
  intro X Γ x y a b
  refine Defined.exN ?_
  intro Y Δ π m i h
  refine Defined.exN ?_
  intro Z Θ ρ n j k
  let l := (m.trans n).ground B
  exact (Defined.arithmetic s ((Expr.num A (n.num h)).eq (a.comp l))).and
    ((Defined.arithmetic s ((Expr.num A k).eq (b.comp l))).and (Defined.test _ (n.num h) k))

variable (h : ModelOf numberTruth B.test B.sets)

def Tracks (A : Numbers B) (h : ModelOf numberTruth B.test B.sets) (m : ℕ) (x y : Obj A) :=
  ∃ i j, num A i = y ∧ num A j = x ∧ (seqNo h m).app i = j

theorem tracks_def (A : Numbers B) (m : ℕ) : WRel (Tracks A h m) := by
  intro X Γ x y a b
  refine Defined.exN ?_
  intro Y Δ π d i f
  refine Defined.exN ?_
  intro Z Θ ρ n j g
  let l := (d.trans n).ground B
  exact (Defined.arithmetic s ((Expr.num A (n.num f)).eq (b.comp l))).and
    ((Defined.arithmetic s ((Expr.num A g).eq (a.comp l))).and ((seqNo h m).defines (n.num f) g))

theorem history_bad (A : Numbers B) (m : ℕ) (i : N)
    (p : Bad (Native A) (num A ((seqNo h m).app i))) :
    Bad (HistoryMove A m) (num A i) := by
  refine simulate s (J:=Native A) (K:=HistoryMove A m) (L:=Tracks A h m)
    (native_def s A) (history_def s A m) (tracks_def s h A m) ?_
    ⟨_,_,rfl,rfl,rfl⟩ p
  rintro x y ⟨a,b,rfl,rfl,rfl⟩ v
  obtain ⟨z,⟨u,w,e,rfl,k⟩,p⟩ := v.move s
  obtain rfl := SetTree.injective A e
  obtain ⟨j,t,g⟩ := child_complete h _ _ _ k
  exact ⟨_,_,p,⟨_,_,rfl,rfl,g⟩,(history_eq _ _ _ _).mpr t⟩

theorem start_bad {m : ℕ} {f : N → N} (p : Script.Path B A m f) :
    ∃ i, Bad (HistoryMove A m) (num A ((baseNo h).app i)) := by
  obtain ⟨i,t⟩ := p.2.1
  refine ⟨i,history_bad s h A _ _ ?_⟩
  rw [start_seq h _ _ _ t]
  exact internal s p

#print axioms start_bad
end Play
end Countable
end Inner

end OneY.WeakTR.Source
