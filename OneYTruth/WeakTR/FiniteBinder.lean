import OneYTruth.WeakTR.BoundedLists

/-! Eliminate an internal finite quantifier by successive adjunction. The target relation may depend on class parameters. -/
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

variable {P : Obj A → Prop}

def UnionFamily (J : Class₂ A) (i z : Obj A) :=
  ∀ u, mem u z ↔ ∃ y, mem y i ∧ J y u

theorem union_def (d : WRel J) (a : Shown B Γ p) (b : Shown B Γ q) :
    Defined B Γ (fun v => UnionFamily J (p v) (q v)) := by
  refine allObj s ?_
  intro Y Δ π m u k
  refine (Defined.arithmetic s (k.mem (b.comp (m.ground B)))).iff (exObj s ?_)
  intro Z Θ ρ n y v
  exact (Defined.arithmetic s (v.mem (a.comp ((m.trans n).ground B)))).and
    (d v (k.comp (n.ground B)))

theorem bind_one (n : N) (a : SetTree.Closed b) (d : WRel J)
    (h : ∀ y, mem y (num A n) → ∀ z, J y z → mem z b)
    (un : ∀ y, mem y (num A n) → ∀ u v, J y u → J y v → u = v) :
    ∃ z, mem z b ∧ UnionFamily J (num A n) z := by
  let T (i : N) := B.test lessIndex n i ∨ ∃ z, mem z b ∧ UnionFamily J (num A i) z
  have t : Defined B (one N R O) T := by
    let r : Term (one N R O).num id := .inl rfl
    refine (Defined.test _ (Term.const n) r).or (exObj s ?_)
    intro Y Δ π m z k
    exact (Defined.arithmetic s (k.mem (.const _ b))).and
      (union_def s (J:=J) d (Expr.num A (m.num r)) k)
  have v : ∀ i, T i := by
    refine numInd s A t (.inr ⟨_,a.empty,?_⟩) ?_
    · exact fun x => iff_of_false (SetTree.zero A _) (fun ⟨_,l,_⟩ => SetTree.zero A _ l)
    intro i k
    by_cases e : B.test lessIndex n (A.raw.S i)
    · exact .inl e
    have l := (A.succ _ _).mp e
    have p := (SetTree.lt_num A i n).mpr l
    obtain ⟨z,m,r⟩ := k.resolve_left (fun v => A.linear.irrefl _ (A.linear.trans _ _ _ l v))
    by_cases u : ∃ x, J (num A i) x
    · obtain ⟨x,q⟩ := u
      obtain ⟨y,b,c⟩ := a.add _ _ m (h _ p _ q)
      refine .inr ⟨y,b,fun j => ?_⟩
      rw [c,r]
      constructor
      · rintro (⟨w,f,g⟩|rfl)
        · exact ⟨_,(SetTree.successor _ _ _).mpr (.inl f),g⟩
        exact ⟨_,(SetTree.successor _ _ _).mpr (.inr rfl),q⟩
      rintro ⟨w,f,g⟩
      rcases (SetTree.successor _ _ _).mp f with f|rfl
      · exact .inl ⟨w,f,g⟩
      exact .inr (un _ p _ _ g q)
    refine .inr ⟨z,m,fun j => (r j).trans (exists_congr fun y => ?_)⟩
    rw [SetTree.successor]
    exact ⟨fun ⟨k,t⟩ => ⟨.inl k,t⟩,fun ⟨k,t⟩ =>
      ⟨k.resolve_right (fun r => u ⟨_,r ▸ t⟩),t⟩⟩
  exact (v n).resolve_left (A.linear.irrefl _)

#print axioms bind_one
end Local
end Countable
end Inner

end OneY.WeakTR.Source
