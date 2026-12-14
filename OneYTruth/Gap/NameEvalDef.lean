import OneYTruth.Gap.NameEquation
import OneYTruth.Gap.HistSort

/-! Uniform definability of name evaluation in the history language.
A formula may read the two atomic relations and the earlier evaluation
rows from the same history. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open Reduct Function OldSyntax NameCode OldDef
open Parse (Node Well)
attribute [local instance] indexOrder
variable {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {π : Arr Y X}
  {k r : ℕ} {i : Arr X (Ix k)} {n d : Arr X Number} {f g p : Var X}

abbrev Rel (k r : ℕ) (X : Base → Type) :=
  ∀ B, X B → Hist.Oracle r B → Sym k B → Sym k B → Prop

abbrev Prev (r : ℕ) (X : Base → Type) :=
  ∀ B, X B → Hist.Oracle r B → Number B → Number B → Obj B → Obj B → Prop

def DefRel (Γ : Ctx X) (E : Rel k r X) :=
  ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
    ∀ {s t : Arr Y (Sym k)}, Letter Δ s → Letter Δ t →
      Hist.Def Δ (fun B y J => E B (π B y) J (s B y) (t B y))

def DefPrev (Γ : Ctx X) (R : Prev r X) :=
  ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
    ∀ {n d : Arr Y Number} {f g : Var Y}, Term Δ (fun B y => num B (n B y)) →
      Term Δ (fun B y => num B (d B y)) → Term Δ f → Term Δ g →
      Hist.Def Δ (fun B y J => R B (π B y) J (n B y) (d B y) (f B y) (g B y))

variable {E M : Rel k r X} {R : Prev r X}

theorem DefRel.comp (h : DefRel Γ E) (l : Map Δ Γ π) :
    DefRel Δ (fun B y => E B (π B y)) :=
  fun _ m _ _ a b => h _ (l.trans m) a b

theorem DefPrev.comp (h : DefPrev Γ R) (l : Map Δ Γ π) :
    DefPrev Δ (fun B y => R B (π B y)) :=
  fun _ m _ _ _ _ a b c t => h _ (l.trans m) a b c t

theorem def_atom (h : DefRel Γ E) (a : Term Γ g) (b : Term Γ p) :
    Hist.Def Γ (fun B x J => Atom B.H (g B x) (p B x) (E B x J)) := by
  apply Hist.Def.exNum
  intro Y Δ π m i u
  apply Hist.Def.exNum
  intro Z Θ ρ e j v
  apply Hist.Def.and (Hist.Def.pure (Def.pair (e (m b)) (e u) v))
  apply Hist.Def.exLetter
  intro W I σ l s w
  apply Hist.Def.exLetter
  intro A Ξ τ q t z
  apply Hist.Def.and (Hist.Def.pure (read (n:=fun B x => i B (ρ B (σ B (τ B x))))
    (q (l (e (m a)))) (q (l (e u))) (w.comp q)))
  apply Hist.Def.and (Hist.Def.pure (read (n:=fun B x => j B (σ B (τ B x)))
    (q (l (e (m a)))) (q (l v)) z))
  exact h _ (m.trans (e.trans (l.trans q))) (w.comp q) z

theorem DefPrev.some (h : DefPrev Γ R) (a : Term Γ (fun B x => num B (n B x)))
    (b : Term Γ f) (c : Term Γ g) :
    Hist.Def Γ (fun B x J => ∃ d, R B x J (n B x) d (f B x) (g B x)) := by
  apply Hist.Def.exNum
  intro Y Δ π m d t
  exact h π m (n:=fun B y => n B (π B y)) (d:=d) (m a) t (m b) (m c)

theorem DefPrev.bump_some (h : DefPrev Γ R) (a : Term Γ (fun B x => num B (n B x)))
    (b : Term Γ f) (c : Term Γ g) :
    Hist.Def Γ (fun B x J => ∃ d, R B x J (bump B.H (n B x)) d (f B x) (g B x)) := by
  suffices Hist.Def Γ (fun B x J => ∃ m, Check.Succ (part B.V) (num B (n B x)) (num B m) ∧
      ∃ d, R B x J m d (f B x) (g B x)) by
    refine this.congr ?_
    intro B x J
    constructor
    · rintro ⟨m,s,v⟩
      have e : m = bump B.H (n B x) :=
        pos_inj (H:=B.H) (Image.ext B.H.model fun z =>
          (s z).trans (pos_bump B.H (n B x) z).symm)
      exact e ▸ v
    exact fun v => ⟨_,pos_bump B.H (n B x),v⟩
  apply Hist.Def.exNum
  intro Y Δ π m j t
  exact (Hist.Def.pure (Def.succ (m a) t)).and
    (DefPrev.some (h.comp m) (n:=j) t (m b) (m c))

theorem def_clause (a : Stage Γ i) (b : Term Γ (fun B x => num B (n B x)))
    (c : Term Γ f) (t : Term Γ g) (l : DefRel Γ E) (m : DefRel Γ M) (h : DefPrev Γ R) :
    Hist.Def Γ (fun B x J => Clause B.H (i B x) (n B x) (f B x) (g B x)
      (E B x J) (M B x J) (fun n p q => ∃ d, R B x J n d p q)) := by
  apply Hist.Def.exObj
  intro Y Δ π e p u
  apply Hist.Def.or ((Hist.Def.pure (Form.node (e c) (e b) 0 u)).and
    (def_atom (l.comp e) (e t) u))
  apply Hist.Def.or ((Hist.Def.pure (Form.node (e c) (e b) 1 u)).and
    (def_atom (m.comp e) (e t) u))
  apply Hist.Def.or ((Hist.Def.pure (Form.node (e c) (e b) 2 u)).and
    (DefPrev.some (h.comp e) (n:=fun B y => n B (π B y)) (e b) u (e t)).neg)
  apply Hist.Def.or
  · apply Hist.Def.and (Hist.Def.pure (Form.node (e c) (e b) 3 u))
    apply Hist.Def.exObj
    intro Z Θ ρ q x v
    apply Hist.Def.exObj
    intro W Ω τ w y z
    apply Hist.Def.and (Hist.Def.pure (Def.pair (w (q u)) (w v) z))
    have r : DefPrev Ω (fun B s => R B (π B (ρ B (τ B s)))) := h.comp (e.trans (q.trans w))
    exact (r.some (n:=fun B s => n B (π B (ρ B (τ B s)))) (w (q (e b))) (w v) (w (q (e t)))).and
      (r.some (n:=fun B s => n B (π B (ρ B (τ B s)))) (w (q (e b))) z (w (q (e t))))
  apply Hist.Def.and (Hist.Def.pure (Form.node (e c) (e b) 4 u))
  apply Hist.Def.exLetter
  intro Z Θ ρ q s v
  apply Hist.Def.and (Hist.Def.pure (v.time.lt (a.comp (e.trans q))))
  apply Hist.Def.exObj
  intro W Ω τ w y z
  apply Hist.Def.and (Hist.Def.pure (push (n:=fun B s => n B (π B (ρ B (τ B s))))
    (w (q (e t))) (w (q (e b))) (v.comp w) z))
  exact DefPrev.bump_some (h.comp (e.trans (q.trans w))) (n:=fun B s => n B (π B (ρ B (τ B s))))
    (w (q (e b))) (w (q u)) z

theorem def_body (a : Stage Γ i) (b : Term Γ (fun B x => num B (n B x)))
    (u : Term Γ (fun B x => num B (d B x))) (c : Term Γ f) (t : Term Γ g)
    (l : DefRel Γ E) (m : DefRel Γ M) (h : DefPrev Γ R) :
    Hist.Def Γ (fun B x J => EvalBody B.H (i B x) (n B x) (d B x) (f B x) (g B x)
      (E B x J) (M B x J) (R B x J)) :=
  (Hist.Def.pure (Form.depth (a:=n) (d:=d) b c u)).and
    ((Hist.Def.pure (NameCode.list (n:=n) a b t)).and
      (def_clause (n:=n) a b c t l m h))

#print axioms def_body
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
