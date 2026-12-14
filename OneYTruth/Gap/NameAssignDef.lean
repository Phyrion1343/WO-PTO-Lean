import OneYTruth.Gap.NameSchedule
import OneYTruth.Gap.EarlyRead

/-! The initial and later candidate-member relations are given by
a single fixed formula on the old carrier. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
attribute [local instance] indexOrder
variable {k : ℕ} {X : Base → Type} {Γ : Ctx X} {s t : Arr X (Sym k)}
  {i : Arr X (Ix k)} {j : Arr X OldDef.Ord} {f : Var X} {n : Arr X Number}

theorem base_def (a : Stage Γ i) (h : Term Γ (fun B x => ordObj B (j B x))) :
    Def Γ (fun B x => i B x = baseDigit B.H k (j B x)) := by
  have e : Def Γ (fun B x => (ofLex (i B x)).1 = zNum B.H) := by
    refine (a.first.graph.eq (zero_graph Γ)).congr fun B x => ?_
    rw [← cast_zNum]
    exact ⟨fun l => Subtype.ext (congrArg (fun z : Obj B => z.val) l),
      fun l => congrArg (num B) l⟩
  have p : Def Γ (fun B x => ∀ t : Fin (k+1),
      ofLex (ofLex (i B x)).2 t = ofLex (ofLex (baseDigit B.H k (j B x))).2 t) := by
    refine Def.finite ?_
    intro t
    by_cases q : t = Fin.last k
    · simp only [baseDigit,setLast,ofLex_toLex,if_pos q]
      exact (Def.eq (a.rest t) h).congr fun B _ => (obj_inj B.H).eq_iff
    simp only [baseDigit,setLast,ofLex_toLex,if_neg q,beginIndex]
    exact ((a.rest t).graph.eq (zero_graph Γ)).congr fun B _ => (obj_inj B.H).eq_iff
  exact (e.and p).congr fun B x =>
    ⟨fun ⟨l,r⟩ => ofLex.injective (Prod.ext l (ofLex.injective (funext r))),
      fun u => by rw [u]; exact ⟨rfl,fun _ => rfl⟩⟩

theorem late_def (a : Stage Γ i) : Def Γ (fun B x => Late B.H (i B x)) := by
  apply Def.neg
  apply Def.exOrd
  intro Y Δ π m j b
  exact base_def (j:=j) (a.comp m) b

theorem initial_def (u : Letter Γ s) (v : Letter Γ t) :
    Def Γ (fun B x => initial (s B x) (t B x)) := by
  apply Def.exOrd
  intro Y Δ π m i h
  apply Def.and (base_def (j:=i) (v.time.comp m) h)
  apply Def.exOrd
  intro Z Θ ρ w j l
  exact (Def.mem l (w h)).and ((base_def (j:=j) (u.time.comp (m.trans w)) l).and
    ((earlyOut_graph (i:=j) l (w (m u.data))).mem
      (earlyOut_graph (i:=fun B y => i B (ρ B y)) (w h) (w (m v.data)))))

theorem bump_well (a : Term Γ f) (l : Term Γ (fun B x => num B (n B x))) :
    Def Γ (fun B x => Parse.Well (part B.V) (f B x) (pos B.H (bump B.H (n B x)))) := by
  simp only [pos,bump_cast]
  apply GraphOf.bind (next_graph (v := fun B x => cast B.H (n B x)) l.graph)
    (R := fun B x v => Parse.Well (part B.V) (f B x) v)
  intro Y Δ π m y b
  exact Form.well (m a) b

theorem lateChild_def (u : Letter Γ s) (v : Letter Γ t)
    (h : DefPrev Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      value (fun i => J (Hist.mark B i)) (t B x).1)) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      LateChild B.H (t B x).1 (value (fun i => J (Hist.mark B i)) (t B x).1)
        (t B x).2 (s B x)) := by
  apply Hist.Def.and (Hist.Def.pure (u.time.lt v.time))
  apply Hist.Def.exNum
  intro Y Δ π m n b
  apply Hist.Def.exObj
  intro Z Θ ρ w f c
  apply Hist.Def.exObj
  intro W Ω σ r g l
  apply Hist.Def.and (Hist.Def.pure (Def.pair (r (w (m v.data))) (r c) l))
  apply Hist.Def.and (Hist.Def.pure (NameCode.list (n:=fun B y => n B (ρ B (σ B y)))
    (v.time.comp (m.trans (w.trans r))) (r (w b)) l))
  apply Hist.Def.and (Hist.Def.pure (bump_well (n:=fun B y => n B (ρ B (σ B y))) (r c) (r (w b))))
  apply Hist.Def.exObj
  intro A Ξ τ d q z
  have e := m.trans (w.trans (r.trans d))
  apply Hist.Def.and (Hist.Def.pure (push (n:=fun B y => n B (ρ B (σ B (τ B y))))
    (d l) (d (r (w b))) (u.comp e) z))
  exact DefPrev.bump_some (h.comp e) (n:=fun B y => n B (ρ B (σ B (τ B y))))
    (d (r (w b))) (d (r c)) z

theorem assign_def (u : Letter Γ s) (v : Letter Γ t)
    (h : DefPrev Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      value (fun i => J (Hist.mark B i)) (t B x).1)) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      assign (fun i => J (Hist.mark B i)) (s B x) (t B x)) :=
  (Hist.Def.pure (initial_def u v)).or
    ((Hist.Def.pure (late_def v.time)).and (lateChild_def u v h))

#print axioms assign_def

end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
