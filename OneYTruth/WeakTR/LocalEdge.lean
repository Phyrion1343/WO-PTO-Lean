import OneYTruth.WeakTR.RequestRow

/-! Read back the double recursion. Its equation refers only to earlier endpoints and strictly smaller prices. -/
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

namespace Language
variable (M : Language A) {H E : X → Class₂ A} {v₁ v₂ v₃ : X → Obj A} {c u k w : Obj A}

abbrev archive := Value M.record

def edge (q x y : Obj A) := M.archive y (pair q x)

def incoming (y : Obj A) : Class₂ A := fun q x => M.edge q x y

def requests (y q p : Obj A) := M.answer M.archive (M.incoming y) y q p

theorem archive_def : WRel M.archive := value_def s (Φ:=M.record) (M.low_record s)

theorem initial (d : Obj A) : WRel (prior M.archive d) :=
  fun i x => (Defined.arithmetic s (i.mem (.const _ d))).and (M.archive_def s i x)

theorem row_exists (o : IsOrd d) : ∃ g, M.sheet (prior M.archive d) d g :=
  M.sheet_exists s (J:=prior M.archive d) (M.initial s d) o

theorem lookup (o : IsOrd d) (v : M.sheet (prior M.archive d) d g) (q x : Obj A) :
    M.edge q x d ↔ mem q d ∧ mem x d ∧ read g q x := by
  unfold edge archive
  rw [solves s (Φ:=M.record) (M.low_record s) M.small o]
  constructor
  · rintro ⟨h,u,a,b,l,m,n,t⟩
    obtain ⟨rfl,rfl⟩ := pair_split l
    exact ⟨m,n,(overlap s (Φ:=M.row (prior M.archive d) d) o o u v m m _).mp t⟩
  exact fun ⟨m,n,t⟩ => ⟨g,v,q,x,rfl,m,n,t⟩

theorem edge_eq (o : IsOrd d) (q x : Obj A) :
    M.edge q x d ↔ mem x d ∧ (mem q x ∨ q = x) ∧
      (∀ i, mem i q → M.edge i x d) ∧ (∀ p, Param x p → (M.requests d q p ↔ M.requests x q p)) := by
  obtain ⟨g,v⟩ := M.row_exists s o
  have step (a : mem q d) (b : mem x d) :
      read g q x ↔ (mem q x ∨ q = x) ∧ (∀ i, mem i q → M.edge i x d) ∧
        (∀ p, Param x p → (M.requests d q p ↔ M.requests x q p)) := by
    rw [v q a x,row,and_iff_right b]
    refine and_congr Iff.rfl (and_congr (forall_congr' fun i => imp_congr_right fun l => ?_)
      (forall_congr' fun p => imp_congr_right fun _ => iff_congr ?_ ?_))
    · rw [M.lookup s o v, and_iff_right (show mem i d from o.1 _ a _ l),and_iff_right b]
      exact and_iff_right l
    · refine exists_congr fun w => and_congr_right fun m =>
        M.localize (member_ord o m) ?_ ?_
      · intro a r z
        have l : mem a d := r.elim (fun b => o.1 _ m _ b) (fun b => b.symm ▸ m)
        exact and_iff_right l
      intro i l z k
      have zk : mem z d := k.elim (fun b => o.1 _ m _ b) (fun b => b.symm ▸ m)
      change (mem i q ∧ read g i z) ↔ M.edge i z d
      rw [M.lookup s o v, and_iff_right (show mem i d from o.1 _ a _ l), and_iff_right zk]
      exact and_iff_right l
    exact M.trim M.archive o b q p
  rw [M.lookup s o v]
  constructor
  · exact fun ⟨a,b,t⟩ => ⟨b,(step a b).mp t⟩
  rintro ⟨b,f,t⟩
  have a : mem q d := f.elim (fun l => o.1 _ b _ l) (fun e => e.symm ▸ b)
  exact ⟨a,b,(step a b).mpr ⟨f,t⟩⟩

#print axioms edge_eq
end Language
end Local
end Countable
end Inner

end OneY.WeakTR.Source
