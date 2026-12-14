import OneYTruth.Gap.OldLogic

/-! Quantification over sorts uniformly represented by their objects
in the old carrier. In particular, the number sort includes precisely
the model's own finite ordinals. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
open BoundedDef (free_lt)
variable {X Y Z : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {Θ : Ctx Z}
    {P Q : Pred X} {f g u : Var X} {π : Arr Y X} {ρ : Arr Z Y}


abbrev Number (B : Base) := Num B.V
abbrev Ord (B : Base) : Type := O B.H

def num (B : Base) (n : Number B) := obj B.H (cast B.H n)
def ordObj (B : Base) (o : Ord B) := obj B.H o

namespace Def

theorem pair (a : Term Γ f) (b : Term Γ g) (c : Term Γ u) :
    Def Γ (fun B x => Graph.Pair (part B.V) (f B x) (g B x) (u B x)) := by
  refine ⟨_,Val.pair_matrix 0 1 2,fun i => if i = 0 then f else if i = 1 then g else u,?_,?_⟩
  · intro i _; dsimp only; split_ifs <;> assumption
  exact fun _ _ => Graph.pair_real 0 1 2

theorem entry (a : Term Γ f) (b : Term Γ g) (c : Term Γ u) :
    Def Γ (fun B x => Graph.Entry (part B.V) (f B x) (g B x) (u B x)) := by
  refine ⟨_,Val.entry_matrix 0 1 2,fun i => if i = 0 then f else if i = 1 then g else u,?_,?_⟩
  · intro i _; dsimp only; split_ifs <;> assumption
  exact fun _ _ => Graph.entry_real 0 1 2

theorem domain (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun B x => Graph.OnDomain (part B.V) (f B x) (g B x)) := by
  refine ⟨_,Val.onDomain_matrix 0 1,fun i => if i = 0 then f else g,?_,?_⟩
  · intro i _; dsimp only; split <;> assumption
  exact fun _ _ => Graph.onDomain_real 0 1

theorem succ (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun B x => Check.Succ (part B.V) (f B x) (g B x)) := by
  refine ⟨_,Val.succ_matrix 0 1,fun i => if i = 0 then f else g,?_,?_⟩
  · intro i _; dsimp only; split <;> assumption
  exact fun _ _ => Check.succ_real 0 1

theorem isNum (a : Term Γ f) : Def Γ (fun B x => ∃ n, num B n = f B x) := by
  refine ⟨_,Val.finite_matrix 0,fun _ => f,fun _ _ => a,fun B x => (Val.finite_real 0).trans ?_⟩
  change Val.Finite (part B.V) (f B x) ↔ _
  constructor
  · intro h
    have m : Mem (part B.V) (f B x) ⟨B.H.omega,B.H.shared⟩ := h _ B.H.omega_head.1
    exact ⟨⟨(f B x).val,(B.H.numbers _).mpr m⟩,rfl⟩
  rintro ⟨i,h⟩
  intro t e
  exact B.H.omega_head.2 _ e _ (h ▸ (show Mem (part B.V) (num B i) ⟨B.H.omega,B.H.shared⟩
    from (B.H.numbers _).mp i.property))

theorem isOrd (a : Term Γ f) : Def Γ (fun B x => ∃ n, ordObj B n = f B x) := by
  have m (i : ℕ) : Matrix false (transSet i) := Val.all_matrix _
    (Val.imp_matrix (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _))))
  have t : Matrix false (ordSet 0) := .both (m _)
    (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (m _)))
  refine ⟨_,t,fun _ => f,fun _ _ => a,fun B x =>
    (Head.ord_real 0 (by decide) (by decide) (by decide)).trans ?_⟩
  change Head.Ord (part B.V) (f B x) ↔ _
  exact ⟨fun e => ⟨asOrd B.H (f B x) e,rfl⟩,
    fun ⟨i,h⟩ => h ▸ ord B.H i⟩

def along (Γ : Ctx X) (c : Var Y) : Ctx (fun B => X B × Y B) :=
  insert (fun B z => c B z.2) (Set.range fun f : Γ => fun B z => f.val B z.1)

theorem exSort (c : Var Y) (a : ∀ B, Y B)
    (sort : Def (up Γ) (fun B z => ∃ y, c B y = z.2))
    {R : ∀ B, X B → Y B → Prop}
    (h : ∀ {Z : Base → Type} {Δ : Ctx Z} (π : Arr Z X), Map Δ Γ π →
      ∀ u : Arr Z Y, Term Δ (fun B z => c B (u B z)) →
        Def Δ (fun B z => R B (π B z) (u B z))) :
    Def Γ (fun B x => ∃ y, R B x y) := by
  classical
  have m : Map (along Γ c) Γ (fun _ => Prod.fst) :=
    fun {f} t => .inr ⟨⟨f,t⟩,rfl⟩
  obtain ⟨p,t,e,d,l⟩ := h _ m (fun _ => Prod.snd) (.inl rfl)
  let v : ℕ → Var (Extend X) := fun i =>
    if e i = (fun B z => c B z.2) then fun _ z => z.2
    else fun B z => e i B (z.1,a B)
  have reads (i) (hi : p.free false i) :
      Term (up Γ) (v i) ∧ ∀ B x y, v i B (x,c B y) = e i B (x,y) := by
    unfold v
    split
    · next h => rw [h]; exact ⟨Term.snd _,fun _ _ _ => rfl⟩
    next ne =>
      rcases (d i hi : e i ∈ along Γ c) with h|⟨u,r⟩
      · exact (ne h).elim
      rw [← r]
      exact ⟨Term.fst u.property,fun _ _ _ => rfl⟩
  let S := fun B z => Sat (part B.V) p (fun i => v i B z)
  have q : Def (up Γ) S := ⟨p,t,v,fun i h => (reads i h).1,fun _ _ => Iff.rfl⟩
  have use (B x y) : S B (x,c B y) ↔ R B x y := by
    refine Iff.trans ?_ (l B (x,y))
    apply (Ren.identity p).transfer _ (fun _ _ => rfl)
    exact fun i h => (reads i h).2 _ _ _
  refine (ex (R:=fun B x t => (∃ y, c B y = t) ∧ S B (x,t)) (sort.and q)).congr ?_
  intro B x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,e⟩
    exact ⟨_,(use B x y).mp e⟩
  exact fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,(use B x y).mpr h⟩

theorem exNum {R : ∀ B, X B → Number B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Number, Term Δ (fun B y => num B (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x => ∃ y, R B x y) :=
  exSort num (fun B => zNum B.H) (isNum (Term.snd _)) h

theorem allNum {R : ∀ B, X B → Number B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Number, Term Δ (fun B y => num B (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x => ∀ y, R B x y) :=
  (exNum (R:=fun B x y => ¬R B x y) (fun π l y t => (h π l y t).neg)).neg.congr fun _ _ => by simp

theorem exOrd {R : ∀ B, X B → Ord B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Ord, Term Δ (fun B y => ordObj B (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x => ∃ y, R B x y) :=
  exSort ordObj (fun B => zero B.H) (isOrd (Term.snd _)) h

end Def
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef
