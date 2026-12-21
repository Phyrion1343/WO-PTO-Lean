import OneYTruth.WeakTR.Prices

/-! Local truth tables with set-sized columns. Recursion is invoked only on a given real order. Its entire bounded output can subsequently be used as a single object. -/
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

def read (g : Obj A) (i x : Obj A) := Graph.Entry (SetTree.V A) g i x

omit [Nonempty N] [Nonempty R] in
theorem read_def (g : Obj A) : WRel (read g) :=
  fun i x => Defined.arithmetic s ((Expr.const _ g).entry i x)

def Dense (Φ : Clause A) (a g : Obj A) := Satisfies Φ a (read g)

omit [Nonempty N] [Nonempty R] in
theorem history_def {p q : X → Obj A} (k : Shown B Γ p) (l : Shown B Γ q) :
    Family B Γ (fun u => prior (read (p u)) (q u)) := by
  intro Y Δ π i x m b c
  exact (Defined.arithmetic s (b.mem (l.comp (m.ground B)))).and
    (Defined.arithmetic s ((k.comp (m.ground B)).entry b c))

theorem dense_def (u : LowClause Φ) (k : Shown B Γ p) (l : Shown B Γ q) :
    Defined B Γ (fun v => Dense Φ (p v) (q v)) := by
  refine allObj s ?_
  intro Y Δ π m i b
  refine (Defined.arithmetic s (b.mem (k.comp (m.ground B)))).imp (allObj s ?_)
  intro Z Θ ρ n x c
  let r := l.comp ((m.trans n).ground B)
  let t := b.comp (n.ground B)
  exact (Defined.arithmetic s (r.entry t c)).iff
    (u (J:=fun z => prior (read (q (π (ρ z)))) (i (ρ z))) (history_def s r t) t c)

def Small (Φ : Clause A) :=
  ∀ a, IsOrd a → ∀ J, WRel J → Satisfies Φ a J →
    ∃ b, ∀ i, mem i a → ∀ x, J i x → mem x b

theorem dense (u : LowClause Φ) (t : Small Φ) (o : IsOrd a) :
    ∃ g, Dense Φ a g := by
  obtain ⟨J,w,p⟩ := recursion s (F:=Φ) u o
  obtain ⟨b,e⟩ := t _ o _ w p
  obtain ⟨g,v⟩ := Play.table s (J:=J) w a b
  have l (i) (h : mem i a) (x) : read g i x ↔ J i x :=
    (v i x).trans ⟨fun r => r.2.2,fun r => ⟨h,e i h x r,r⟩⟩
  refine ⟨g,?_⟩
  intro i h x
  have r : prior (read g) i = prior J i := by
    funext j z
    exact propext (and_congr_right fun b => l j (o.1 _ h _ b) z)
  rw [l _ h,p i h,r]

def Value (Φ : Clause A) (i x : Obj A) :=
  ∃ a g, IsOrd a ∧ mem i a ∧ Dense Φ a g ∧ read g i x

theorem value_def (u : LowClause Φ) : WRel (Value Φ) := by
  intro X Γ i x p q
  refine exObj s ?_
  intro Y Δ π m a r
  refine exObj s ?_
  intro Z Θ ρ n g t
  let b := r.comp (n.ground B)
  let l := (m.trans n).ground B
  exact (Defined.arithmetic s b.ordinal).and ((Defined.arithmetic s ((p.comp l).mem b)).and
    ((dense_def s u b t).and (Defined.arithmetic s (t.entry (p.comp l) (q.comp l)))))

#print axioms dense
#print axioms value_def
end Local
end Countable
end Inner

end OneY.WeakTR.Source
