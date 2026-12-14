import OneYTruth.Gap.HistLogic
import OneYTruth.Gap.OldClock

namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
open Reduct Function NameCode Uniform
variable {k d : ℕ} {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y}

namespace Def
theorem exNum {R : ∀ B, X B → Number B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Number, Term Δ (fun B y => num B (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x J => ∃ y, R B x y J) :=
  exSort num (fun B => zNum B.H) (OldDef.Def.isNum (Term.snd _)) h

theorem allNum {R : ∀ B, X B → Number B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Number, Term Δ (fun B y => num B (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x J => ∀ y, R B x y J) :=
  (exNum (R:=fun B x y J => ¬R B x y J) (fun π l y t => (h π l y t).neg)).neg.congr fun _ _ _ => by simp

theorem exOrd {R : ∀ B, X B → Ord B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Ord, Term Δ (fun B y => ordObj B (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x J => ∃ y, R B x y J) :=
  exSort ordObj (fun B => zero B.H) (OldDef.Def.isOrd (Term.snd _)) h


theorem existsVec {R : ∀ B, X B → (Fin k → O B.H) → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : ∀ B, Y B → Fin k → O B.H,
        (∀ j, Term Δ (fun B y => obj B.H (v B y j))) →
        Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x J => ∃ v, R B x v J) := by
  induction k generalizing X with
  | zero =>
    have l : Map Γ Γ (fun _ => id) := fun {_} t => t
    refine (h _ l (fun _ _ => Fin.elim0) (fun j => Fin.elim0 j)).congr ?_
    intro B x J
    exact ⟨fun t => ⟨_,t⟩,fun ⟨v,h⟩ => Subsingleton.elim v (Fin.elim0 : Fin 0 → O B.H) ▸ h⟩
  | succ k ih =>
    suffices Def Γ (fun B x J => ∃ z, ∃ v : Fin k → O B.H, R B x (Fin.cons z v) J) by
      refine this.congr ?_
      intro B x J
      exact ⟨fun ⟨z,v,h⟩ => ⟨_,h⟩,
        fun ⟨v,t⟩ => ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using t⟩⟩
    apply Def.exOrd
    intro Y Δ π p z a
    apply ih
    intro Z Θ ρ q v d
    refine h _ (p.trans q) (fun B x => Fin.cons (z B (ρ B x)) (v B x)) ?_
    intro j
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact q a
    | succ j => simp only [Fin.cons_succ]; exact d j

theorem exIndex {R : ∀ B, X B → Ix k B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (Ix k), Stage Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x J => ∃ v, R B x v J) := by
  suffices Def Γ (fun B x J => ∃ a : Number B, ∃ v : Fin (k+1) → O B.H, R B x (toLex (a,toLex v)) J) by
    exact this.congr fun _ _ _ => ⟨fun ⟨_,_,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ => ⟨(ofLex i).1,ofLex (ofLex i).2,t⟩⟩
  apply Def.exNum
  intro Y Δ π p z a
  apply existsVec
  intro Z Θ ρ q v d
  exact h _ (p.trans q) (fun B x => toLex (z B (ρ B x),toLex (v B x))) ⟨q a,d⟩

theorem exLetter {R : ∀ B, X B → Sym k B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (Sym k), Letter Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x J => ∃ v, R B x v J) := by
  suffices Def Γ (fun B x J => ∃ a b, R B x (a,b) J) by
    exact this.congr fun _ _ _ => by simp
  apply exIndex
  intro Y Δ π p i d
  apply Def.exObj
  intro Z Θ ρ q v e
  exact h _ (p.trans q) (fun B x => (i B (ρ B x),v B x)) ⟨d.comp q,e⟩

theorem exMoment {R : ∀ B, X B → At k B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (At k), Moment Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x J => ∃ v, R B x v J) := by
  suffices Def Γ (fun B x J => ∃ i n m, R B x (toLex (i,toLex (n,m))) J) by
    exact this.congr fun _ _ _ => ⟨fun ⟨_,_,_,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ =>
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


theorem allLetter {R : ∀ B, X B → Sym k B → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Arr Y (Sym k), Letter Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x J => ∀ y, R B x y J) :=
  (exLetter (R:=fun B x y J => ¬R B x y J) (fun π l y t => (h π l y t).neg)).neg.congr
    fun _ _ _ => by simp

theorem bindVec {v : Fin k → Var X} (a : ∀ j, GraphOf Γ (v j))
    {R : ∀ B, X B → (Fin k → Obj B) → Oracle d B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Fin k → Var Y, (∀ i, Term Δ (u i)) →
        Def Δ (fun B y => R B (π B y) (fun i => u i B y))) :
    Def Γ (fun B x => R B x (fun i => v i B x)) := by
  induction k generalizing X with
  | zero =>
    have l : Map Γ Γ (fun _ => id) := fun {_} t => t
    exact h _ l v (fun i => Fin.elim0 i)
  | succ k ih =>
    refine bind (a 0) (R:=fun B x z => R B x (Fin.cons z (fun j => v j.succ B x))) ?_ |>.congr ?_
    case refine_2 =>
      intro B x J
      exact iff_of_eq (congrArg (fun w => R B x w J)
        (Fin.cons_self_tail (fun i => v i B x)))
    intro Y Δ π m z b
    refine ih (v:=fun i B y => v i.succ B (π B y)) (fun i => (a i.succ).comp m)
      (R:=fun B y t => R B (π B y) (Fin.cons (z B y) t)) ?_
    intro Z Θ ρ n u e
    let f : Fin (k+1) → Var Z := Fin.cons (fun B w => z B (ρ B w)) u
    have q (i) : Term Θ (f i) := by
      cases i using Fin.cases with
      | zero => exact n b
      | succ j => simpa only [f,Fin.cons_succ] using e j
    refine (h _ (m.trans n) f q).congr ?_
    intro B w J
    apply iff_of_eq
    apply congrArg (fun t => R B (π B (ρ B w)) t J)
    funext i
    cases i using Fin.cases <;> simp [f]

end Def

noncomputable def mark (B : Base) (p : At k B) (i : Fin (k+2)) :=
  obj B.H ((accum B.H).sums (digits (cast B.H) (compressed B.H p)) i)

theorem query {p : Arr X (At k)} {f : Var X} (a : Moment Γ p) (b : GraphOf Γ f) :
    Def Γ (fun B x (J : Oracle (k+2) B) => J (mark B (p B x)) (f B x)) := by
  refine Def.bind b (R:=fun B x t (J : Oracle (k+2) B) => J (mark B (p B x)) t) ?_
  intro Y Δ π m z t
  refine Def.bindVec (v:=fun i B y => mark B (p B (π B y)) i) ((a.comp m).tick)
    (R:=fun B y w (J : Oracle (k+2) B) => J w (z B y)) ?_
  intro Z Θ ρ n u e
  exact Def.read e (n t)

#print axioms query
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
