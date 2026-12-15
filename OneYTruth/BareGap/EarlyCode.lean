import OneYTruth.Gap.ScheduleFormula
import OneYTruth.Gap.NameScheduledEval
import OneYTruth.Gap.LatePresent

/-! The first block supplies names directly from old levels. No truth
predicate for the union of all these levels is needed. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
namespace Blocks
variable {B : Base} {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y}
    {s t : Arr X (Sym 0)} {i j : Arr X (Ix 0)} {n m d : Arr X Number}
    {f g z : Var X}
noncomputable section

def digit (B : Base) : ℕ → Number B
  | 0 => zNum B.H
  | n+1 => bump B.H (digit B n)

def lead (p : At 0 B) := (ofLex (ofLex p).1).1

def active (n : ℕ) : Hist.Body 0 := fun B p _ _ => lead p = digit B n

theorem digit_graph (n : ℕ) : NumGraph Γ (fun B _ => digit B n) := by
  induction n with
  | zero => exact z_graph Γ
  | succ n h => exact h.bumped

theorem active_def (n : ℕ) : Hist.Elementary (active n) := by
  intro X Γ p z h w
  exact Hist.Def.pure (NumGraph.eq (n:=fun B x => lead (p B x))
    h.stage.first.graph (digit_graph n))

def matchOld (s t : Sym 0 B) :=
  ∃ i, s.1 = baseDigit B.H 0 i ∧ ∃ j, t.1 = baseDigit B.H 0 j ∧
    EarlyOut B.H i s.2 = EarlyOut B.H j t.2

theorem matchOld_def (a : Letter Γ s) (b : Letter Γ t) :
    Def Γ (fun B x => matchOld (s B x) (t B x)) := by
  apply Def.exOrd
  intro Y Δ π m i h
  apply Def.and (base_def (j:=i) (a.time.comp m) h)
  apply Def.exOrd
  intro Z Θ ρ l j k
  exact (base_def (j:=j) (b.time.comp (m.trans l)) k).and
    ((earlyOut_graph (i:=fun B y => i B (ρ B y)) (l h) (l (m a.data))).eq
      (earlyOut_graph (i:=j) k (l (m b.data))))

def oldChild (i : Ix 0 B) (x : Obj B) :=
  ∃ s a, childKey s a = x ∧ initial s (i,a)
def oldSame (x : Obj B) :=
  ∃ s t : Sym 0 B, eqKey s t = x ∧ matchOld s t

def early : Hist.Body 0 := fun B p x _ =>
  let i := (ofLex p).1
  let r := (ofLex (ofLex p).2).1
  lead p = zNum B.H ∧ ((r = one B ∧ oldChild i x) ∨ (r = two B ∧ oldSame x))

theorem oldChild_def (a : Stage Γ i) (w : Term Γ z) :
    Hist.Def Γ (fun B x (_ : Hist.Oracle 2 B) => oldChild (i B x) (z B x)) := by
  apply Hist.Def.exLetter
  intro Y Δ π m s b
  apply Hist.Def.exObj
  intro Z Θ ρ l t e
  have v : Letter Θ (fun B x => (i B (π B (ρ B x)),t B x)) := ⟨a.comp (m.trans l),e⟩
  exact (Hist.Def.pure ((pair_graph (b.comp l).graph e.graph).eq
    (l (m w)).graph)).and (Hist.Def.pure (initial_def (b.comp l) v))

theorem oldSame_def (w : Term Γ z) :
    Hist.Def Γ (fun B x (_ : Hist.Oracle 2 B) => oldSame (z B x)) := by
  apply Hist.Def.exLetter
  intro Y Δ π m s a
  apply Hist.Def.exLetter
  intro Z Θ ρ l t b
  exact (Hist.Def.pure ((pair_graph (a.comp l).graph b.graph).eq
    (l (m w)).graph)).and (Hist.Def.pure (matchOld_def (a.comp l) b))

theorem early_def : Hist.Elementary early := by
  intro X Γ p z h w
  have b : NumGraph Γ (fun B x => (ofLex (ofLex (p B x)).2).1) := h.left.graph
  have l := z_graph Γ
  exact (Hist.Def.pure (NumGraph.eq (n:=fun B x => lead (p B x)) h.stage.first.graph l)).and
    (((Hist.Def.pure (b.eq l.bumped)).and (oldChild_def h.stage w)).or
      ((Hist.Def.pure (b.eq l.bumped.bumped)).and (oldSame_def w)))

#print axioms early_def
#print axioms active_def
end
end Blocks
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
