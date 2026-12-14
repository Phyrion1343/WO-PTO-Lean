import OneYTruth.Gap.OldSize

/-! Uniform old-carrier definability of the physical stamp for every
history clock phase, including nonstandard depth and operation numbers.
The external fold induction runs over the fixed key coordinates only. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
open BoundedDef (free_lt)
variable {X Y Z : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {Θ : Ctx Z}
    {P Q : Pred X} {f g u : Var X} {π : Arr Y X} {ρ : Arr Z Y}

open NameCode Uniform
variable {k : ℕ}

abbrev At (k : ℕ) (B : Base) : Type := Phase B.H k

structure Moment (Γ : Ctx X) (p : Arr X (At k)) : Prop where
  stage : Stage Γ (fun B x => (ofLex (p B x)).1)
  left : Term Γ (fun B x => num B (ofLex (ofLex (p B x)).2).1)
  right : Term Γ (fun B x => num B (ofLex (ofLex (p B x)).2).2)

variable {p q : Arr X (At k)}

theorem Moment.comp (h : Moment Γ p) (l : Map Δ Γ π) :
    Moment Δ (fun B y => p B (π B y)) :=
  ⟨h.stage.comp l,l h.left,l h.right⟩

theorem exMoment {R : ∀ B, X B → At k B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (At k), Moment Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => ∃ v, R B x v) := by
  suffices Def Γ (fun B x => ∃ i n m, R B x (toLex (i,toLex (n,m)))) by
    exact this.congr fun _ _ => ⟨fun ⟨_,_,_,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ =>
      ⟨(ofLex i).1,(ofLex (ofLex i).2).1,(ofLex (ofLex i).2).2,t⟩⟩
  apply exIndex
  intro Y Δ π l i a
  apply Def.exNum
  intro Z Θ ρ m n b
  apply Def.exNum
  intro W Ω τ e u d
  exact h _ (l.trans (m.trans e))
    (fun B z => toLex (i B (ρ B (τ B z)),toLex (n B (τ B z),u B z)))
    ⟨a.comp (m.trans e),e b,d⟩

theorem allMoment {R : ∀ B, X B → At k B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (At k), Moment Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => ∀ v, R B x v) :=
  (exMoment (R:=fun B x y => ¬R B x y) (fun π l y t => (h π l y t).neg)).neg.congr fun _ _ => by simp

theorem Moment.digit (h : Moment Γ p) (i : Fin (k+2)) :
    GraphOf Γ (fun B x => obj B.H (digits (cast B.H) (compressed B.H (p B x)) i)) := by
  cases i using Fin.cases with
  | zero =>
    simp only [digits,Fin.cons_zero,compressed,ofLex_toLex]
    exact h.stage.first.graph
  | succ i =>
    by_cases a : i = Fin.last k
    · simp only [digits,Fin.cons_succ,compressed,ofLex_toLex,if_pos a]
      exact strip_graph (n:=fun B x => (ofLex (ofLex (p B x)).2).2)
        (strip_graph (n:=fun B x => (ofLex (ofLex (p B x)).2).1)
          (h.stage.rest i).graph h.left) h.right
    simp only [digits,Fin.cons_succ,compressed,ofLex_toLex,if_neg a]
    exact (h.stage.rest i).graph

theorem fold_graph {d : ∀ B, X B → Fin k → O B.H}
    (h : ∀ i, GraphOf Γ (fun B x => obj B.H (d B x i))) (n : ℕ) :
    GraphOf Γ (fun B x => obj B.H ((accum B.H).fold (d B x) n)) := by
  induction n with
  | zero => exact zero_graph Γ
  | succ n ih =>
    by_cases l : n < k
    · simp only [Accum.fold,dif_pos l]
      exact add_graph ih (h ⟨n,l⟩)
    simp only [Accum.fold,dif_neg l]
    exact ih

theorem Moment.tick (h : Moment Γ p) (i : Fin (k+2)) :
    GraphOf Γ (fun B x => obj B.H ((accum B.H).sums
      (digits (cast B.H) (compressed B.H (p B x))) i)) :=
  fold_graph (d:=fun B x => digits (cast B.H) (compressed B.H (p B x))) h.digit _

#print axioms Moment.tick
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef
