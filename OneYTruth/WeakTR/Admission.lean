import OneYTruth.WeakTR.BadRegion

/-! For each port ordinal, admissibility tests the isolated play with precisely the strictly earlier answers. The choice of a larger port interval is made after the old parameters. -/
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

structure Rules (A : Numbers B) where
  shape : Class₂ A
  localMove : Class₂ A → Obj A → Class₂ A
  legal : WRel shape
  low : ∀ {X : Type} {Γ : Ctx N R O X} {H : X → Class₂ A} {i : X → Obj A},
    Family B Γ H → Shown B Γ i → Family B Γ (fun v => localMove (H v) (i v))

namespace Rules
variable (M : Rules A)

def clause (H : Class₂ A) (i x : Obj A) :=
  M.shape i x ∧ ¬Bad (M.localMove H i) x

theorem admissible : LowClause M.clause := by
  intro X Γ H i x h l k
  exact (M.legal l k).and (bad_def s (H:=fun v => M.localMove (H v) (i v))
    (M.low (H:=H) h l) k).neg

structure Book (D : Obj A) (J : Class₂ A) : Prop where
  dom : SetTree.Build.Ord D
  wide : WRel J
  eq : Satisfies M.clause D J

theorem book (o : SetTree.Build.Ord a) : ∃ J, M.Book a J := by
  obtain ⟨J,u,v⟩ := recursion s (F:=M.clause) (M.admissible s) o
  exact ⟨J,o,u,v⟩

variable {M} (h : M.Book a J)
include h

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Book.at_port (l : mem i a) :
    J i x ↔ M.shape i x ∧ ¬Bad (M.localMove (prior J i) i) x :=
  h.eq _ l _

omit [Nonempty N] [Nonempty R] in
theorem Book.interval (_l : mem i a) : WRel (M.localMove (prior J i) i) := by
  intro X Γ y z u v
  have e : Family B Γ (fun _ => prior J i) := by
    intro Y Δ π p q m r t
    exact (Defined.arithmetic s (r.mem (.const _ i))).and (h.wide r t)
  exact M.low (H:=fun _ : X => prior J i) e (Expr.const (ground B Γ) i)
    (show Map Γ Γ id from ⟨fun x => x,fun x => x,fun x => x⟩) u v

theorem Book.bad (l : mem i a) (k : M.shape i x) (n : ¬J i x) :
    ∃ y, M.localMove (prior J i) i x y ∧ Bad (M.localMove (prior J i) i) y :=
  Bad.move s (Classical.byContradiction (fun g => n ((h.at_port l).mpr ⟨k,g⟩)))

theorem Book.agree (r : M.Book b K) (v : ∀ i, mem i a → mem i b) :
    ∀ i, mem i a → ∀ x, J i x ↔ K i x :=
  agreement s h.wide r.wide h.dom h.eq r.eq v

theorem Book.grow (u : SetTree.Build.Ord b) (v : ∀ i, mem i a → mem i b) :
    ∃ K, M.Book b K ∧ ∀ i, mem i a → ∀ x, J i x ↔ K i x := by
  obtain ⟨K,r⟩ := M.book s u
  exact ⟨K,r,h.agree s r v⟩

theorem Book.freeze (l : mem i a) (p : Obj A) :
    ∃ b, SetTree.Closed b ∧ mem p b ∧ ∀ x, mem x b →
      (Bad (M.localMove (prior J i) i) x ↔ Bad (within (M.localMove (prior J i) i) b) x) :=
  Play.freeze s (J:=M.localMove (prior J i) i) (h.interval s l) p

#print axioms Book.freeze
#print axioms Book.grow
end Rules
end Play
end Countable
end Inner

end OneY.WeakTR.Source
