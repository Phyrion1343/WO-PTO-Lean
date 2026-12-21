import OneYTruth.WeakTR.ClassClosure

/-! Real equality in the new class sort is insensitive to the choice of names. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {U V : Ctx N R (Cl N R) X} {T : Ctx N R (Cl N R) Y}
  {S : Ctx N R (Cl N R) Z} {H G : X → Cl N R} {p q : Rule N R}

def Respect (B : Structure N R O) (E : Cl N R) :=
  ∀ i U V, B.read U = B.read V → (E i U ↔ E i V)

structure Related (B : Structure N R O) (U : Ctx N R (Cl N R) X) (x y : X) : Prop where
  n : ∀ i, i ∈ U.num → i x = i y
  r : ∀ u, u ∈ U.real → B.read (u x) = B.read (u y)
  c : ∀ e, e ∈ U.ord → ∀ i a b, B.read a = B.read b → (e x i a ↔ e y i b)

namespace Related
variable {x y : X}
theorem num (a : Related B U x y) {i} (h : Term U.num i) : i x = i y := by
  rcases h with h|⟨_,h⟩
  · exact a.n _ h
  exact (h _).trans (h _).symm

theorem real (a : Related B U x y) {i} (h : Term U.real i) :
    B.read (i x) = B.read (i y) := by
  rcases h with h|⟨_,h⟩
  · exact a.r _ h
  rw [h,h]

theorem num_bind (a : Related B U x y) (i : N) : Related B U.n (x,i) (y,i) := by
  constructor
  · rintro _ (rfl|⟨⟨_,m⟩,rfl⟩)
    · rfl
    exact a.n _ m
  · rintro _ ⟨⟨_,m⟩,rfl⟩
    exact a.r _ m
  rintro _ ⟨⟨_,m⟩,rfl⟩
  exact a.c _ m

theorem real_bind (a : Related B U x y) (i : R) : Related B U.s (x,i) (y,i) := by
  constructor
  · rintro _ ⟨⟨_,m⟩,rfl⟩
    exact a.n _ m
  · rintro _ (rfl|⟨⟨_,m⟩,rfl⟩)
    · rfl
    exact a.r _ m
  rintro _ ⟨⟨_,m⟩,rfl⟩
  exact a.c _ m
end Related

theorem Expr.respect (d : Expr B U P) {x y : X} (a : Related B U x y) : P x ↔ P y := by
  induction d with
  | bot => rfl
  | eq i j | test _ i j => simp only [a.num i,a.num j]
  | bit i r =>
    simp only [a.num i]
    exact Iff.of_eq (congrFun (a.real r) _)
  | call h i r =>
    simp only [a.num i]
    exact a.c _ h _ _ _ (a.real r)
  | arrow _ _ g k => exact imp_congr (g a) (k a)
  | num _ h => exact forall_congr' fun i => h (a.num_bind i)
  | real _ h => exact forall_congr' fun i => h (a.real_bind i)

/-- A recursive operator has no implicit class parameters. Once every earlier row
respects real equality, so does the newly calculated row. -/
theorem Op.respect {E : Cl N R} (d : Op B p) (a : Respect B E) : Respect B (p E) := by
  let U : Ctx N R (Cl N R) (N × R) :=
    ⟨{Prod.fst},{Prod.snd},{fun _ => E}⟩
  have v : Visible B U (fun _ => E) := by
    apply Visible.var; exact Set.mem_singleton _
  have t : Visible B U (fun _ => p E) := d (H:=fun _ => E) v
  have g : Expr B U (fun x => p E x.1 x.2) :=
    t _ (Sub.self U) Prod.fst Prod.snd (.inl rfl) (.inl rfl)
  intro i u v h
  apply g.respect (x:=(i,u)) (y:=(i,v))
  constructor
  · rintro _ rfl; rfl
  · rintro _ rfl; exact h
  rintro _ rfl
  exact a

def extAt (B : Structure N R O) (E : Cl N R) (i : N) :=
  ∀ u v, B.read u = B.read v → (E i u ↔ E i v)

theorem Seal.errors {E : Cl N R} (e : Seal B E) (s : Basis B) :
    B.sets (fun i => ¬ extAt B E i) := by
  let V := CtxOf N R N {id} ∅ (Seal B)
  let U := V.s.s
  have x : Term V.s.real Prod.snd := .inl (.inl rfl)
  have x' : Term U.real (fun t => t.1.2) := (Sub.s V.s).1.real x
  have y : Term U.real Prod.snd := .inl (.inl rfl)
  have i : Term V.num id := .inl rfl
  have a : Expr B U (fun t => E t.1.1 t.1.2) :=
    e.visible _ ((Sub.s V).trans (Sub.s _)) _ _ i.lift.lift x'
  have b : Expr B U (fun t => E t.1.1 t.2) :=
    e.visible _ ((Sub.s V).trans (Sub.s _)) _ _ i.lift.lift y
  have m : Expr B U (fun t => B.read t.1.2 = B.read t.2) := by
    have l : Term U.n.num Prod.snd := .inl (.inl rfl)
    have d : Expr B U (fun t => ∀ j, B.mem j t.1.2 ↔ B.mem j t.2) :=
      .num ((Expr.bit l x'.lift).iff (Expr.bit l y.lift))
    exact d.congr fun t => ⟨fun q => funext fun j => propext (q j),
      fun q j => Iff.of_eq (congrFun q j)⟩
  exact s.separate _ (.neg (.real (.real (m.arrow (a.iff b)))))

theorem Seal.respect {E : Cl N R} (e : Seal B E) (s : Basis B) : Respect B E := by
  obtain ⟨I,p,d,t⟩ := e.2
  have step (i : N) (prev : ∀ j, I.inDom j → I.lt j i → extAt B E j) : extAt B E i := by
    have z : Respect B (cut I E i) := by
      intro j u v h
      exact and_congr_right fun k => and_congr_right fun l => prev j k l u v h
    intro u v h
    rw [t,t]; exact and_congr Iff.rfl (d.respect z i u v h)
  have good (i : N) (h : I.inDom i) : extAt B E i := by
    by_contra n
    obtain ⟨j,_,m,l⟩ := minimum I.wo.2 (e.errors s) ⟨i,h,n⟩
    exact m (step j (fun k u v => Classical.byContradiction (l k u v)))
  exact fun i => step i (fun j m _ => good j m)

theorem Closed.respect {E : Cl N R} (a : Closed B E) (s : Basis B) : Respect B E := by
  obtain ⟨E',e,p,d,rfl⟩ := a
  exact d.respect (e.respect s)

#print axioms Closed.respect
end Flat

end OneY.WeakTR.Source
