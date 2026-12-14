import OneYTruth.Gap.HistCode
import OneYTruth.Gap.OldSort

namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
open Reduct Function
variable {k : ℕ} {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y}
    {P Q : Property k X} {π : Arr Y X}

namespace Def

theorem or (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x J => P B x J ∨ Q B x J) :=
  (p.neg.and q.neg).neg.congr fun _ _ _ => by tauto

theorem imp (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x J => P B x J → Q B x J) :=
  (p.and q.neg).neg.congr fun _ _ _ => by tauto

theorem iff (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x J => P B x J ↔ Q B x J) :=
  ((p.imp q).and (q.imp p)).congr fun _ _ _ => by tauto

theorem ex {R : ∀ B, X B → Obj B → Oracle k B → Prop}
    (h : Def (up Γ) (fun B z => R B z.1 z.2)) :
    Def Γ (fun B x J => ∃ y, R B x y J) := by
  classical
  obtain ⟨φ,e,d,t⟩ := h
  let g := fun i B (x : X B) => e i B (x,NatPlus.wObj B.H)
  let slot := fun i => if e i = (fun _ z => z.2) then 0 else i+1
  have old (i) (l : φ.used i) (ne : e i ≠ fun _ z => z.2) :
      Term Γ (g i) ∧ e i = fun B z => g i B z.1 := by
    rcases (d i l : e i ∈ up Γ) with h|⟨u,r⟩
    · exact (ne h).elim
    unfold g
    rw [← r]
    exact ⟨u.property,rfl⟩
  refine ⟨.ex (φ.rename slot),g,?_,fun B x J => ?_⟩
  · intro i l
    obtain ⟨j,z,w⟩ := φ.support slot (i+1) l
    have ne : e j ≠ fun _ z => z.2 := by
      intro h
      simp [slot,h] at w
    simp only [slot,if_neg ne,Nat.succ.injEq] at w
    subst j
    exact (old i z ne).1
  refine exists_congr fun y => (φ.transfer J slot _ _ ?_).trans (t B (x,y) J)
  intro i l
  unfold slot
  split
  · next p => rw [p]; rfl
  next p => exact (congrFun (congrFun (old i l p).2 B) (x,y)).symm

theorem exObj {R : ∀ B, X B → Obj B → Oracle k B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Var Y, Term Δ u → Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x J => ∃ y, R B x y J) :=
  ex (h _ (Map.fst Γ) _ (Term.snd _))

theorem allObj {R : ∀ B, X B → Obj B → Oracle k B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Var Y, Term Δ u → Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x J => ∀ y, R B x y J) :=
  (exObj (R:=fun B x y J => ¬R B x y J) (fun π l y t => (h π l y t).neg)).neg.congr
    fun _ _ _ => by simp

theorem bind {u : Var X} (h : GraphOf Γ u) {R : ∀ B, X B → Obj B → Oracle k B → Prop}
    (d : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Var Y, Term Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => R B x (u B x)) := by
  have q := (pure h).and (d _ (Map.fst Γ) _ (Term.snd _))
  exact (ex (R:=fun B x y J => u B x = y ∧ R B x y J) q).congr fun _ _ _ => by simp

theorem exSort (c : Var Y) (a : ∀ B, Y B)
    (sort : OldDef.Def (up Γ) (fun B z => ∃ y, c B y = z.2))
    {R : ∀ B, X B → Y B → Oracle k B → Prop}
    (h : ∀ {Z : Base → Type} {Δ : Ctx Z} (π : Arr Z X), Map Δ Γ π →
      ∀ u : Arr Z Y, Term Δ (fun B z => c B (u B z)) →
        Def Δ (fun B z => R B (π B z) (u B z))) :
    Def Γ (fun B x J => ∃ y, R B x y J) := by
  classical
  have m : Map (OldDef.Def.along Γ c) Γ (fun _ => Prod.fst) :=
    fun {f} t => .inr ⟨⟨f,t⟩,rfl⟩
  obtain ⟨p,e,d,l⟩ := h _ m (fun _ => Prod.snd) (.inl rfl)
  let v : ℕ → Var (Extend X) := fun i =>
    if e i = (fun B z => c B z.2) then fun _ z => z.2
    else fun B z => e i B (z.1,a B)
  have reads (i) (hi : p.used i) :
      Term (up Γ) (v i) ∧ ∀ B x y, v i B (x,c B y) = e i B (x,y) := by
    unfold v
    split
    · next h => rw [h]; exact ⟨Term.snd _,fun _ _ _ => rfl⟩
    next ne =>
      rcases (d i hi : e i ∈ OldDef.Def.along Γ c) with h|⟨u,r⟩
      · exact (ne h).elim
      rw [← r]
      exact ⟨Term.fst u.property,fun _ _ _ => rfl⟩
  let S := fun B z J => p.eval J (fun i => v i B z)
  have q : Def (up Γ) S := ⟨p,v,fun i h => (reads i h).1,fun _ _ _ => Iff.rfl⟩
  have use (B x y J) : S B (x,c B y) J ↔ R B x y J :=
    (p.same J (fun i hi => (reads i hi).2 _ _ _)).trans (l B (x,y) J)
  refine (ex (R:=fun B x t J => (∃ y, c B y = t) ∧ S B (x,t) J) ((pure sort).and q)).congr ?_
  intro B x J
  constructor
  · rintro ⟨_,⟨y,rfl⟩,e⟩
    exact ⟨_,(use B x y J).mp e⟩
  exact fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,(use B x y J).mpr h⟩

end Def
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
