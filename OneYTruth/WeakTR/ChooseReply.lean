import OneYTruth.WeakTR.InteriorTable

/-! Reify the simultaneous response as an internally definable assignment on a total domain. -/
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

def Picks (d g w x y : Obj A) :=
  (mem x d ∧ Label g w x y) ∨ (¬mem x d ∧ y = num A A.raw.zero)

omit [Nonempty N] [Nonempty R] in
theorem choose (c : Total d g w) :
    ∃ F, MapDef F ∧ ∀ x, mem x d → ∀ y, Label g w x y ↔ F x = y := by
  have t (x) : ∃! y, Picks d g w x y := by
    by_cases p : mem x d
    · obtain ⟨a,b,h⟩ := c x p
      refine ⟨a,.inl ⟨p,b⟩,?_⟩
      rintro y (⟨_,m⟩|⟨m,_⟩)
      · exact h y m
      exact (m p).elim
    refine ⟨_,.inr ⟨p,rfl⟩,?_⟩
    rintro y (⟨m,_⟩|⟨_,m⟩)
    · exact (p m).elim
    exact m
  let F x := (t x).choose
  have k (x y) : Picks d g w x y ↔ F x = y := by
    exact ⟨fun h => ((t x).choose_spec.2 _ h).symm,fun h => h ▸ (t x).choose_spec.1⟩
  refine ⟨F,?_,?_⟩
  · intro X Γ x y h l
    have a : Defined B Γ (fun z => Picks d g w (x z) (y z)) :=
      ((Defined.arithmetic s (h.mem (.const _ _))).and
        (label_def s (.const _ _) (.const _ _) h l)).or
        ((Defined.arithmetic s (h.mem (.const _ _))).neg.and
          (Defined.arithmetic s (l.eq (.const _ _))))
    exact a.congr fun _ => k _ _
  intro x l y
  rw [← k]
  exact ⟨fun h => .inl ⟨l,h⟩,fun h => (h.resolve_right (fun t => t.1 l)).2⟩

theorem labels (v : MapDef F) (o : IsOrd u) (a : mem w u)
    (k : ∀ x, mem x d → mem (F x) w ∨ F x = w) :
    ∃ g, Total d g w ∧ ∀ x, mem x d → Label g w x (F x) := by
  obtain ⟨g,h⟩ := Play.table s (J:=fun x y => F x = y) v d u
  have b (x) (m : mem x d) : Label g w x (F x) :=
    ⟨k _ m,(h _ _).mpr ⟨m,(k _ m).elim (fun l => o.1 _ a _ l) (fun l => l.symm ▸ a),rfl⟩⟩
  exact ⟨g,fun x m => ⟨_,b _ m,fun _ l => ((h _ _).mp l.2).2.2.symm⟩,b⟩

#print axioms choose
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
