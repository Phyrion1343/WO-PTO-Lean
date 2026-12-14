import OneYTruth.Gap.NameSchedule

/-! Uniformity of the three forms of history lookup. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
open Reduct Function OldDef NameCode Uniform OldSyntax
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
attribute [local instance] indexOrder
variable {k : ℕ} {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y}
    {s t : Arr X (Sym k)} {i j : Arr X (Ix k)} {n m d : Arr X Number}
    {f g z : Var X}

noncomputable abbrev oracle {k : ℕ} {B : Base} (J : Hist.Oracle (k+2) B) : History k B :=
  fun p => J (Hist.mark B p)

def NumGraph (Γ : Ctx X) (a : Arr X Number) :=
  GraphOf Γ (fun B x => num B (a B x))

theorem z_graph (Γ : Ctx X) : NumGraph Γ (fun B _ => zNum B.H) := zero_graph Γ

theorem NumGraph.bumped (a : NumGraph Γ n) : NumGraph Γ (fun B x => bump B.H (n B x)) := by
  unfold NumGraph num
  simp only [bump_cast]
  exact next_graph (v:=fun B x => cast B.H (n B x)) a

theorem NumGraph.eq (a : NumGraph Γ n) (b : NumGraph Γ m) :
    Def Γ (fun B x => n B x = m B x) :=
  (GraphOf.eq a b).congr fun B _ => (pos_inj (H:=B.H)).eq_iff

theorem NumGraph.comp (a : NumGraph Γ n) {π : Arr Y X} (l : Map Δ Γ π) :
    NumGraph Δ (fun B x => n B (π B x)) := GraphOf.comp (u:=fun B x => num B (n B x)) a l

theorem ask (p : Stage Γ i) (a : NumGraph Γ n) (b : NumGraph Γ d) (w : GraphOf Γ z) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      oracle J (time (i B x) (n B x) (d B x)) (z B x)) := by
  suffices Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) =>
      ∃ r e, n B x = r ∧ d B x = e ∧ oracle J (time (i B x) r e) (z B x)) by
    exact this.congr fun _ _ _ => by simp
  apply Hist.Def.exNum
  intro Y Δ π l r h
  apply Hist.Def.exNum
  intro Z Θ ρ m e t
  have v := l.trans m
  have dr : NumGraph Θ (fun B x => r B (ρ B x)) := (m h).graph
  have de : NumGraph Θ e := t.graph
  refine (Hist.Def.pure ((a.comp v).eq dr)).and
    ((Hist.Def.pure ((b.comp v).eq de)).and ?_)
  exact Hist.query (p:=fun B x => time (i B (π B (ρ B x))) (r B (ρ B x)) (e B x))
    ⟨p.comp v,m h,t⟩ (w.comp v)

theorem prev_def (a : Stage Γ i) :
    DefPrev Γ (fun B x (J : Hist.Oracle (k+2) B) => value (oracle J) (i B x)) := by
  intro Y Δ π l n d f g b c u v
  exact ask (a.comp l) (z_graph _) (d:=d) c.graph
    (pair_graph b.graph (pair_graph u.graph v.graph))

theorem child_def (a : Letter Γ s) (b : Letter Γ t) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) => child (oracle J) (s B x) (t B x)) :=
  ask b.time (z_graph _).bumped (z_graph _) (pair_graph a.graph b.data.graph)

theorem same_def (a : Letter Γ s) (b : Letter Γ t) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) => same (oracle J) (s B x) (t B x)) := by
  have key := pair_graph a.graph b.graph
  have left := ask a.time (z_graph _).bumped.bumped (z_graph _) key
  have right := ask b.time (z_graph _).bumped.bumped (z_graph _) key
  have l := Hist.Def.pure (a.time.lt b.time) (k:=k+2)
  refine ((l.and right).or (l.neg.and left)).congr ?_
  intro B x J
  by_cases m : (s B x).1 < (t B x).1
  · simp only [m,true_and,not_true,false_and,or_false,same,two,one,eqKey,max_eq_right m.le]
  simp only [m,false_and,not_false_eq_true,true_and,false_or,same,two,one,eqKey,max_eq_left (le_of_not_gt m)]

theorem member_def (a : Letter Γ s) (b : Letter Γ t) :
    Hist.Def Γ (fun B x (J : Hist.Oracle (k+2) B) => member (oracle J) (s B x) (t B x)) := by
  apply Hist.Def.exLetter
  intro Y Δ π l u t
  exact (child_def t (b.comp l)).and (same_def (a.comp l) t)

#print axioms prev_def
#print axioms same_def
#print axioms member_def
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval.Schedule
