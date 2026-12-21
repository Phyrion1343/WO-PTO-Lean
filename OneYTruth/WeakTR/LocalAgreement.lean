import OneYTruth.WeakTR.LocalTables

/-! The graph defined by existence of a table agrees pointwise with every local recursion. This step does not quantify over classes inside the source formula. -/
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

theorem overlap (o : IsOrd a) (p : IsOrd b)
    (v : Dense Φ a g) (w : Dense Φ b h) (l : mem i a) (k : mem i b) :
    ∀ x, read g i x ↔ read h i x := by
  rcases SetTree.Build.compare a b o p with r|rfl|r
  · exact agreement s (J:=read g) (K:=read h) (read_def s g) (read_def s h)
      o v w (fun _ t => p.1 _ r _ t) _ l
  · exact agreement s (J:=read g) (K:=read h) (read_def s g) (read_def s h)
      o v w (fun _ t => t) _ l
  exact fun x => (agreement s (J:=read h) (K:=read g) (read_def s h) (read_def s g)
    p w v (fun _ t => o.1 _ r _ t) _ k x).symm

theorem value_iff (o : IsOrd a) (v : Dense Φ a g) (l : mem i a) :
    Value Φ i x ↔ read g i x := by
  constructor
  · rintro ⟨b,h,p,k,u,t⟩
    exact (overlap s p o u v k l _).mp t
  exact fun t => ⟨a,g,o,l,v,t⟩

theorem solves (u : LowClause Φ) (t : Small Φ) (o : IsOrd i) (x : Obj A) :
    Value Φ i x ↔ Φ (prior (Value Φ) i) i x := by
  obtain ⟨a,l,r⟩ := ordinal_next o
  obtain ⟨g,v⟩ := dense s (Φ:=Φ) u t l
  have e : prior (Value Φ) i = prior (read g) i := by
    funext j z
    exact propext (and_congr_right fun m => value_iff s l v (l.1 _ r.1 _ m))
  rw [value_iff s l v r.1,e]
  exact v _ r.1 _

#print axioms solves
end Local
end Countable
end Inner

end OneY.WeakTR.Source
