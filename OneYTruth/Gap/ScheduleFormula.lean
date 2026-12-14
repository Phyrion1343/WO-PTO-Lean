import OneYTruth.Gap.ScheduleQuery
import OneYTruth.Gap.NameAssignDef

namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {k : ℕ} {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y}
    {s t : Arr X (Sym k)} {i j : Arr X (Ix k)} {n m d : Arr X Number}
    {f g z : Var X}


theorem first_def (a : Stage Γ i) (b : Term Γ (fun B x => num B (d B x))) (v : Term Γ z) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      first (oracle J) (i B x) (d B x) (z B x)) := by
  apply Hist.Def.exNum
  intro Y Δ π l n e
  apply Hist.Def.exObj
  intro Z Θ ρ m f c
  apply Hist.Def.exObj
  intro W Λ τ r g u
  have q := l.trans (m.trans r)
  have p := a.comp q
  have ge := r (m e)
  refine (Hist.Def.pure ((pair_graph ge.graph (pair_graph (r c).graph u.graph)).eq
    (q v).graph)).and ?_
  refine def_body (n:=fun B x => n B (ρ B (τ B x))) (d:=fun B x => d B (π B (ρ B (τ B x))))
    (E:=fun _ _ J => same (oracle J)) (M:=fun _ _ J => member (oracle J))
    p ge (q b) (r c) u (by intro _ _ _ _ _ _ x y; exact same_def x y)
      (by intro _ _ _ _ _ _ x y; exact member_def x y) (prev_def p)

theorem compare_def (a : Letter Γ s) (b : Letter Γ t) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      compare (oracle J) (s B x) (t B x)) := by
  apply Hist.Def.and
  · apply Hist.Def.allLetter
    intro Y Δ π m u e
    refine (child_def e (a.comp m)).imp ?_
    apply Hist.Def.exLetter
    intro Z Θ ρ l v d
    exact (child_def d (b.comp (m.trans l))).and (same_def (e.comp l) d)
  apply Hist.Def.allLetter
  intro Y Δ π m v e
  refine (child_def e (b.comp m)).imp ?_
  apply Hist.Def.exLetter
  intro Z Θ ρ l u d
  exact (child_def d (a.comp (m.trans l))).and (same_def d (e.comp l))

theorem third_def (w : Term Γ z) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) => third (oracle J) (z B x)) := by
  apply Hist.Def.exLetter
  intro Y Δ π m s a
  apply Hist.Def.exLetter
  intro Z Θ ρ l t b
  exact (Hist.Def.pure ((pair_graph (a.comp l).graph b.graph).eq
    (l (m w)).graph)).and (compare_def (a.comp l) b)

theorem second_def (a : Stage Γ i) (w : Term Γ z) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      second (oracle J) (i B x) (z B x)) := by
  apply Hist.Def.exLetter
  intro Y Δ π m s b
  apply Hist.Def.exObj
  intro Z Θ ρ l t e
  have q := a.comp (m.trans l)
  have v : Letter Θ (fun B x => (i B (π B (ρ B x)),t B x)) := ⟨q,e⟩
  exact (Hist.Def.pure ((pair_graph (b.comp l).graph e.graph).eq
    (l (m w)).graph)).and (assign_def (b.comp l) v (prev_def q))

theorem elementary (k : ℕ) : Hist.Elementary (process k) := by
  intro X Γ p z h w
  have b : NumGraph Γ (fun B x => (ofLex (ofLex (p B x)).2).1) := h.left.graph
  have l := z_graph Γ
  exact ((Hist.Def.pure (b.eq l)).and
    (first_def (d:=fun B x => (ofLex (ofLex (p B x)).2).2) h.stage h.right w)).or
    (((Hist.Def.pure (b.eq l.bumped)).and (second_def h.stage w)).or
      ((Hist.Def.pure (b.eq l.bumped.bumped)).and (third_def w)))

#print axioms elementary
#print axioms first_def
#print axioms third_def
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
