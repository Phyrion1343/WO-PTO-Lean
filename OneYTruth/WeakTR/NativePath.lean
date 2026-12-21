import OneYTruth.WeakTR.GoodRanks
import OneYTruth.WeakTR.ScriptInduction

/-! The same path and ranking machinery applies to the genuine coded numerical expansion step. No assumption that the number model is standard. -/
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

def Native (A : Numbers B) (x y : Obj A) :=
  ∃ i j, num A i = x ∧ num A j = y ∧ B.test Script.moveIndex i j

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem native_eq (A : Numbers B) (i j : N) :
    Native A (num A i) (num A j) ↔ B.test Script.moveIndex i j := by
  constructor
  · rintro ⟨a,b,l,r,t⟩
    obtain rfl := SetTree.injective A l
    obtain rfl := SetTree.injective A r
    exact t
  exact fun t => ⟨_,_,rfl,rfl,t⟩

theorem native_def (A : Numbers B) : WRel (Native A) := by
  intro X Γ x y a b
  refine Defined.exN ?_
  intro Y Δ π m i h
  refine Defined.exN ?_
  intro Z Θ ρ n j k
  let l := (m.trans n).ground B
  exact (Defined.arithmetic s ((Expr.num A (n.num h)).eq (a.comp l))).and
    ((Defined.arithmetic s ((Expr.num A k).eq (b.comp l))).and (Defined.test _ (n.num h) k))

theorem number_graph {f : N → N} (r : ∃ u, ∀ i j, B.mem (A.raw.pair i j) u ↔ f i = j) :
    Indexed (fun i => num A (f i)) := by
  obtain ⟨u,p⟩ := r
  apply of_graph s
  intro X Γ i x h k
  have v : Defined B Γ (fun y => ∃ j, before B u (i y) j ∧ num A j = x y) := by
    refine Defined.exN ?_
    intro Y Δ π m j c
    exact (Defined.before_def (Term.const _) (m.num h) c).and
      (Defined.arithmetic s ((Expr.num A c).eq (k.comp (m.ground B))))
  exact v.congr fun y => by simp only [before_iff A,p,exists_eq_left']

theorem internal {f : N → N} {m : ℕ} (p : Script.Path B A m f) :
    Bad (Native A) (num A (f A.raw.zero)) :=
  ⟨_,number_graph s (A:=A) (f:=f) p.1,rfl,fun i => (native_eq _ _ _).mpr (p.2.2 i)⟩

theorem measured (A : Numbers B) :
    ∃ t w, Ranking (Native A) (omega A) t w :=
  rank s (J:=Native A) (native_def s A) _

theorem forward (h : ¬Bad (Native A) x) (e : Native A x y) : ¬Bad (Native A) y :=
  fun u => h ((Bad.iff_step s (J:=Native A) (native_def s A)).mpr ⟨y,e,u⟩)

#print axioms internal
#print axioms measured
end Play
end Countable
end Inner

end OneY.WeakTR.Source
