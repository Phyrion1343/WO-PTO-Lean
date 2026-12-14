import OneYTruth.Gap.NameList

/-! Pure uniform tests for words of names, including reading,
extension, and the check that every coordinate is below a stage. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameCode
open Reduct Function OldDef
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
  {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {π : Arr Y X}

variable {b : Arr X (Ix k)} {n : Arr X Number} {s : Arr X (Sym k)} {f g : Var X}

theorem read (a : Term Γ g) (l : Term Γ (fun B x => num B (n B x))) (t : Letter Γ s) :
    Def Γ (fun B x => Read B.H (g B x) (n B x) (s B x)) := by
  refine t.graph.bind (R:=fun B x z => Graph.Entry (part B.V) (g B x) (num B (n B x)) z) ?_
  exact fun _ m _ h => Def.entry (m a) (m l) h

theorem push (a : Term Γ g) (l : Term Γ (fun B x => num B (n B x))) (t : Letter Γ s)
    (u : Term Γ f) :
    Def Γ (fun B x => Push B.H (g B x) (n B x) (s B x) (f B x)) := by
  apply Def.allObj
  intro Y Δ π m z h
  exact (Def.mem h (m u)).iff ((Def.mem h (m a)).or
    (h.graph.eq (pair_graph (m l).graph (t.graph.comp m))))

theorem list (a : Stage Γ b) (l : Term Γ (fun B x => num B (n B x))) (t : Term Γ g) :
    Def Γ (fun B x => ListOf B.H (b B x) (n B x) (g B x)) := by
  have test : Def Γ (fun B x => ∀ i : Number B, cast B.H i < cast B.H (n B x) →
      ∃ s : Symbol B.H k, s.1 < b B x ∧ Read B.H (g B x) i s) := by
    apply Def.allNum
    intro Y Δ π m i d
    apply Def.imp (Def.mem d (m l))
    apply exLetter
    intro Z Θ ρ q v h
    exact (h.time.lt (a.comp (m.trans q))).and
      (read (n:=fun B y => i B (ρ B y)) (q (m t)) (q d) h)
  exact ((Def.domain t l).and test).congr fun _ _ => ⟨fun e => ⟨e.1,e.2⟩,fun h => ⟨h.dom,h.low⟩⟩

#print axioms list
end OmegaY.PTO.Gap.Thin.HeadClock.NameCode
