import OneYTruth.Gap.OldDef

/-! Closure under simultaneous substitution, Booleans and quantifiers.
All formula constructions are uniform in the old carrier. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
open BoundedDef (free_lt)
variable {X Y Z : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {Θ : Ctx Z}
    {P Q : Pred X} {f g u : Var X} {π : Arr Y X} {ρ : Arr Z Y}

theorem renameOld {p : Formula} (m : Matrix false p) (d : ℕ → ℕ) (b : ℕ)
    (bd : ∀ i, p.free false i → d i < b) :
    ∃ q, Matrix false q ∧ (∀ i, q.free false i → ∃ t, p.free false t ∧ i = d t) ∧
      ∀ {U : Type} {V : ℕ → U → U → Prop} (σ : ℕ → U), Sat V q σ ↔ Sat V p (σ ∘ d) := by
  induction m generalizing d b with
  | eq i j =>
    refine ⟨.eq (d i) (d j),.eq _ _,?_,fun {_ _} _ => Iff.rfl⟩
    rintro _ ⟨_,rfl|rfl⟩
    · exact ⟨i,⟨rfl,.inl rfl⟩,rfl⟩
    exact ⟨j,⟨rfl,.inr rfl⟩,rfl⟩
  | mem i j =>
    refine ⟨bel (d i) (d j),.mem _ _,?_,fun {_ _} _ => Iff.rfl⟩
    rintro _ ⟨_,rfl|rfl⟩
    · exact ⟨i,⟨rfl,.inl rfl⟩,rfl⟩
    exact ⟨j,⟨rfl,.inr rfl⟩,rfl⟩
  | neg _ ih =>
    obtain ⟨q,h,l,a⟩ := ih d b bd
    exact ⟨q.neg,.neg h,l,fun {_ _} σ => not_congr (a σ)⟩
  | both _ _ ih jh =>
    obtain ⟨q,h,l,a⟩ := ih d b (fun i v => bd i (.inl v))
    obtain ⟨r,k,t,w⟩ := jh d b (fun i v => bd i (.inr v))
    refine ⟨q.and r,.both h k,?_,fun {_ _} σ => and_congr (a σ) (w σ)⟩
    rintro i (c|c)
    · obtain ⟨z,f,s⟩ := l _ c
      exact ⟨z,.inl f,s⟩
    obtain ⟨z,f,s⟩ := t _ c
    exact ⟨z,.inr f,s⟩
  | @exists' p i _ _ ih =>
    have ok (t : ℕ) (f : p.free false t) : update d i b t < b+1 := by
      by_cases e : t = i
      · subst t; simp
      rw [update_of_ne e]
      exact (bd t ⟨fun _ => e,f⟩).trans (Nat.lt_succ_self _)
    obtain ⟨q,h,l,a⟩ := ih (update d i b) (b+1) ok
    refine ⟨.ex b q,.exists' _ rfl h,?_,fun {_ _} σ => ?_⟩
    · rintro t ⟨n,m⟩
      obtain ⟨v,e,o⟩ := l _ m
      have f : v ≠ i := by rintro rfl; simp [n rfl] at o
      exact ⟨v,⟨fun _ => f,e⟩,o.trans (update_of_ne f _ _)⟩
    refine exists_congr fun x => ((a _).trans ?_)
    apply (Ren.identity p).transfer _ (fun _ _ => rfl)
    intro t free
    by_cases n : t = i
    · subst t; simp
    have e := bd t ⟨fun _ => n,free⟩
    simp only [id_eq,comp_apply,update_of_ne n,update_of_ne e.ne]
  | @bd p i j ne _ ih =>
    have lt := bd j ⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩
    have ok (t : ℕ) (f : p.free false t) : update d i b t < b+1 := by
      by_cases e : t = i
      · subst t; simp
      rw [update_of_ne e]
      exact (bd t ⟨fun _ => e,.inr f⟩).trans (Nat.lt_succ_self _)
    obtain ⟨q,h,l,a⟩ := ih (update d i b) (b+1) ok
    refine ⟨bounded b (d j) q,.bd _ _ lt.ne' h,?_,fun {U V} σ => ?_⟩
    · rintro t ⟨n,m|m⟩
      · exact ⟨j,⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩,m.2.resolve_left (n rfl)⟩
      obtain ⟨v,e,o⟩ := l _ m
      have f : v ≠ i := by rintro rfl; simp [n rfl] at o
      exact ⟨v,⟨fun _ => f,.inr e⟩,o.trans (update_of_ne f _ _)⟩
    have fixed (x : U) : Sat V p (update σ b x ∘ update d i b) ↔
        Sat V p (update (σ ∘ d) i x) := by
      apply (Ren.identity p).transfer _ (fun _ _ => rfl)
      intro t free
      by_cases n : t = i
      · subst t; simp
      have e := bd t ⟨fun _ => n,.inr free⟩
      simp only [id_eq,comp_apply,update_of_ne n,update_of_ne e.ne]
    simp only [Sat,bounded,bel,Real,update_self,update_of_ne lt.ne,update_of_ne ne.symm,comp_apply]
    exact exists_congr fun x => and_congr Iff.rfl ((a _).trans (fixed x))



theorem Term.fst (h : Term Γ f) : Term (up Γ) (fun B z => f B z.1) :=
  .inr ⟨⟨f,h⟩,rfl⟩

theorem Term.snd (Γ : Ctx X) : Term (up Γ) (fun _ z => z.2) := .inl rfl

theorem Term.comp (h : Term Γ f) (l : Map Δ Γ π) : Term Δ (fun B y => f B (π B y)) :=
  l h

theorem Map.fst (Γ : Ctx X) : Map (up Γ) Γ (fun _ => Prod.fst) := fun {_} h => h.fst

theorem Map.trans (m : Map Δ Γ π) (n : Map Θ Δ ρ) :
    Map Θ Γ (fun B z => π B (ρ B z)) := fun {_} h => n (m h)

theorem Map.up (m : Map Δ Γ π) :
    Map (OldDef.up Δ) (OldDef.up Γ) (fun B z => (π B z.1,z.2)) := by
  rintro _ (rfl|⟨t,rfl⟩)
  · exact Term.snd _
  exact (m t.property).fst

namespace Def

theorem ambient (h : Def Γ P) (B : Base) {S : Type} {Ω : Set (S → B.U)}
    (env : S → X B)
    (ok : ∀ ⦃u⦄, Term Γ u → BoundedDef.Term Ω (fun s => (u B (env s)).val)) :
    BoundedDef.Def B.V Ω (fun s => P B (env s)) := by
  classical
  obtain ⟨p,m,e,d,t⟩ := h
  let v := fun i s => if p.free false i then e i B (env s) else NatPlus.wObj B.H
  have l (i) : BoundedDef.Term Ω (fun s => (v i s).val) := by
    by_cases a : p.free false i
    · simpa only [v,if_pos a] using ok (d _ a)
    simp only [v,if_neg a]
    exact BoundedDef.Term.const _
  refine (BoundedDef.Def.head B.H m v l).congr fun s => Iff.trans ?_ (t _ _)
  apply (Ren.identity p).transfer _ (fun _ _ => rfl)
  intro i a
  simp [v,a]

theorem congr (p : Def Γ P) (e : ∀ B x, P B x ↔ Q B x) : Def Γ Q :=
  (show P = Q from funext fun B => funext fun x => propext (e B x)) ▸ p

theorem comp (p : Def Γ P) (l : Map Δ Γ π) : Def Δ (fun B y => P B (π B y)) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q,m,fun i B y => e i B (π B y),fun i h => l (d i h),fun _ _ => t _ _⟩

theorem fst (p : Def Γ P) : Def (up Γ) (fun B z => P B z.1) := p.comp (Map.fst Γ)

theorem neg (p : Def Γ P) : Def Γ (fun B x => ¬P B x) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q.neg,.neg m,e,d,fun B x => not_congr (t B x)⟩

theorem and (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x => P B x ∧ Q B x) := by
  obtain ⟨p,m,e,d,t⟩ := p
  obtain ⟨q,n,l,j,v⟩ := q
  obtain ⟨p',m',a,s⟩ := renameOld m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨q',n',b,u⟩ := renameOld n (fun i => 2*i+1) (2*width q+2)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  let pair := fun i => if i%2 = 0 then e (i/2) else l (i/2)
  have left (i) : pair (2*i) = e i := by simp [pair]
  have right (i) : pair (2*i+1) = l i := by
    simp (disch := omega) only [pair,if_neg,show (2*i+1)/2 = i by omega]
  refine ⟨p'.and q',.both m' n',pair,?_,fun B x =>
    and_congr ((s _).trans ?_) ((u _).trans ?_)⟩
  · rintro i (h|h)
    · obtain ⟨z,r,rfl⟩ := a _ h
      rw [left]
      exact d z r
    obtain ⟨z,r,rfl⟩ := b _ h
    rw [right]
    exact j z r
  · simpa only [comp_def,left] using t B x
  · simpa only [comp_def,right] using v B x

theorem or (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x => P B x ∨ Q B x) :=
  (p.neg.and q.neg).neg.congr fun _ _ => by tauto

theorem imp (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x => P B x → Q B x) :=
  (p.and q.neg).neg.congr fun _ _ => by tauto

theorem iff (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x => P B x ↔ Q B x) :=
  ((p.imp q).and (q.imp p)).congr fun _ _ => by tauto

theorem eq (l : Term Γ f) (r : Term Γ g) : Def Γ (fun B x => f B x = g B x) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i = 0 then f else g,?_,fun B x => ?_⟩
  · intro i _; dsimp only; split <;> assumption
  simp [Sat,Real]

theorem mem (l : Term Γ f) (r : Term Γ g) :
    Def Γ (fun B x => Mem (part B.V) (f B x) (g B x)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i = 0 then f else g,?_,fun B x => ?_⟩
  · intro i _; dsimp only; split <;> assumption
  simp [Sat,Real,bel,Mem]

theorem ex {R : ∀ B, X B → Obj B → Prop} (h : Def (up Γ) (fun B z => R B z.1 z.2)) :
    Def Γ (fun B x => ∃ y, R B x y) := by
  classical
  obtain ⟨φ,m,e,d,t⟩ := h
  let a := fun B : Base => NatPlus.wObj B.H
  let g := fun i B (x : X B) => e i B (x,a B)
  let slot := fun i => if e i = (fun _ z => z.2) then 0 else i+1
  obtain ⟨q,n,s,w⟩ := renameOld m slot (width φ+2) (by
    intro i l
    have := BoundedDef.free_lt l
    unfold slot
    split <;> omega)
  let v := fun i => g (i-1)
  have old (i) (l : φ.free false i) (ne : e i ≠ fun _ z => z.2) :
      Term Γ (g i) ∧ e i = fun B z => g i B z.1 := by
    rcases (d i l : e i ∈ up Γ) with h|⟨u,r⟩
    · exact (ne h).elim
    unfold g
    rw [← r]
    exact ⟨u.property,rfl⟩
  refine ⟨.ex 0 q,.exists' _ rfl n,v,?_,?_⟩
  · rintro i ⟨f,l⟩
    obtain ⟨j,z,rfl⟩ := s _ l
    have ne : e j ≠ fun _ z => z.2 := by
      intro h
      exact f rfl (if_pos h)
    unfold slot v
    rw [if_neg ne,Nat.add_sub_cancel]
    exact (old j z ne).1
  intro B x
  let σ := fun i => v i B x
  refine exists_congr fun y => (w _).trans (Iff.trans ?_ (t B (x,y)))
  apply (Ren.identity φ).transfer _ (fun _ _ => rfl)
  intro i l
  simp only [id_eq,comp_apply,slot]
  split
  · next p => rw [update_self,p]
  next p =>
    rw [update_of_ne (by omega)]
    exact (congrFun (congrFun (old i l p).2 B) (x,y)).symm


theorem exObj {R : ∀ B, X B → Obj B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Var Y, Term Δ u → Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x => ∃ y, R B x y) :=
  ex (h _ (Map.fst Γ) _ (Term.snd _))

theorem allObj {R : ∀ B, X B → Obj B → Prop}
    (h : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Var Y, Term Δ u → Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x => ∀ y, R B x y) :=
  (exObj (R:=fun B x y => ¬R B x y) (fun π l y t => (h π l y t).neg)).neg.congr fun _ _ => by simp

theorem top (Γ : Ctx X) : Def Γ (fun _ _ => True) := by
  refine (exObj (Γ:=Γ) (R:=fun _ _ y => y = y) (fun _ _ _ t => eq t t)).congr ?_
  exact fun B _ => ⟨fun _ => trivial,fun _ => ⟨NatPlus.wObj B.H,rfl⟩⟩

theorem finite {I : Type} [Fintype I] {p : I → Pred X} (h : ∀ i, Def Γ (p i)) :
    Def Γ (fun B x => ∀ i, p i B x) := by
  classical
  have pick (s : Finset I) : Def Γ (fun B x => ∀ i ∈ s, p i B x) := by
    induction s using Finset.induction_on with
    | empty => exact (top Γ).congr fun _ _ => by simp
    | @insert i s _ ih => exact ((h i).and ih).congr fun _ _ => by simp
  simpa only [Finset.mem_univ,forall_const] using pick Finset.univ

theorem any {I : Type} [Fintype I] {p : I → Pred X} (h : ∀ i, Def Γ (p i)) :
    Def Γ (fun B x => ∃ i, p i B x) :=
  (finite fun i => (h i).neg).neg.congr fun _ _ => by simp

end Def

theorem Term.graph (h : Term Γ u) : GraphOf Γ u :=
  Def.eq h.fst (Term.snd _)

namespace GraphOf

theorem comp (h : GraphOf Γ u) (l : Map Δ Γ π) :
    GraphOf Δ (fun B y => u B (π B y)) := Def.comp h l.up

theorem fst (h : GraphOf Γ u) : GraphOf (up Γ) (fun B z => u B z.1) :=
  h.comp (Map.fst Γ)

theorem bind (h : GraphOf Γ u) {R : ∀ B, X B → Obj B → Prop}
    (d : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ v : Var Y, Term Δ v → Def Δ (fun B y => R B (π B y) (v B y))) :
    Def Γ (fun B x => R B x (u B x)) := by
  have q := Def.and h (d _ (Map.fst Γ) _ (Term.snd _))
  exact (Def.ex (R:=fun B x y => u B x = y ∧ R B x y) q).congr fun _ _ => by simp

theorem eq (h : GraphOf Γ f) (l : GraphOf Γ g) : Def Γ (fun B x => f B x = g B x) := by
  refine l.bind (R:=fun B x v => f B x = v) ?_
  intro Y Δ π m u a
  exact Def.comp h (π:=fun B y => (π B y,u B y)) (by
    rintro _ (rfl|⟨t,rfl⟩)
    · exact a
    exact m t.property)

theorem mem (h : GraphOf Γ f) (l : GraphOf Γ g) :
    Def Γ (fun B x => Mem (part B.V) (f B x) (g B x)) := by
  refine h.bind (R:=fun B x v => Mem (part B.V) v (g B x)) ?_
  intro Y Δ π m u a
  exact (l.comp m).bind (R:=fun B y v => Mem (part B.V) (u B y) v)
    (fun _ n _ b => Def.mem (n a) b)

end GraphOf
#print axioms GraphOf.bind
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef
