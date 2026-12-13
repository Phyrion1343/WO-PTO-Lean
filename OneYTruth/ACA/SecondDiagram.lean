import OneYTruth.ACA.SecondTheory

/-! The two-sorted diagram. Number equality is quotiented and set names
are identified extensionally by their traces on the number domain. -/
namespace OneY.PairPTO.ACA.Second.Theory
open Function Formula

structure Diagram (T : Theory) where
  G : Set T.Cond
  inhabited : G.Nonempty
  dir : ∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, z ≤ x ∧ z ≤ y
  full : ∀ p, ∃ c ∈ G, Cond.settles p c

namespace Diagram
variable {T : Theory} (M : Diagram T) {p q : Formula}

def Has (p : Formula) := ∃ c ∈ M.G, c.pushes p

theorem contains (h : T.proves p) : M.Has p := by
  obtain ⟨c,a⟩ := M.inhabited
  exact ⟨c,a,prop1 h fun _ m => holds_imp.mpr fun _ => m⟩

theorem together (a : M.Has p) (b : M.Has q) :
    ∃ c ∈ M.G, c.pushes p ∧ c.pushes q := by
  obtain ⟨x,u,i⟩ := a
  obtain ⟨y,v,j⟩ := b
  obtain ⟨c,w,l,m⟩ := M.dir x u y v
  exact ⟨c,w,Cond.strengthen l i,Cond.strengthen m j⟩

theorem has_neg (p : Formula) : M.Has p.neg ↔ ¬M.Has p := by
  constructor
  · intro h a
    obtain ⟨c,_,i,j⟩ := M.together a h
    exact c.close i j
  · intro h
    obtain ⟨c,a,b|b⟩ := M.full p
    · exact ⟨_,a,b⟩
    · exact (h ⟨_,a,b.1⟩).elim

theorem has_and (p q : Formula) : M.Has (.and p q) ↔ M.Has p ∧ M.Has q := by
  constructor
  · rintro ⟨c,m,t⟩
    exact ⟨⟨_,m,prop1 t fun _ k => holds_imp.mpr fun a =>
      (holds_and.mp (holds_imp.mp k a)).1⟩,
      ⟨_,m,prop1 t fun _ k => holds_imp.mpr fun a => (holds_and.mp (holds_imp.mp k a)).2⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨c,m,i,j⟩ := M.together a b
    exact ⟨_,m,prop2 i j fun _ h k => holds_imp.mpr fun z =>
      holds_and.mpr ⟨holds_imp.mp h z,holds_imp.mp k z⟩⟩

theorem has_imp (p q : Formula) : M.Has (.imp p q) ↔ (M.Has p → M.Has q) := by
  simp [imp, M.has_neg, M.has_and, not_and]

theorem has_ex (x : Nat) (p : Formula) :
    M.Has (.ex x p) ↔ ∃ y q, Ren (update id x y) id p q ∧ M.Has q := by
  constructor
  · intro h
    obtain ⟨c,a,b|b⟩ := M.full (.ex x p)
    · exact ((M.has_neg _).mp ⟨_,a,b⟩ h).elim
    obtain ⟨y,q,r,t⟩ := b.2.1 x p rfl
    exact ⟨y,q,r,_,a,t⟩
  · rintro ⟨y,q,r,t⟩
    exact (M.has_imp _ _).mp (M.contains (logic (.introNum r))) t

theorem has_exSet (x : Nat) (p : Formula) :
    M.Has (.exSet x p) ↔ ∃ y q, Ren id (update id x y) p q ∧ M.Has q := by
  constructor
  · intro h
    obtain ⟨c,a,b|b⟩ := M.full (.exSet x p)
    · exact ((M.has_neg _).mp ⟨_,a,b⟩ h).elim
    obtain ⟨y,q,r,t⟩ := b.2.2 x p rfl
    exact ⟨y,q,r,_,a,t⟩
  · rintro ⟨y,q,r,t⟩
    exact (M.has_imp _ _).mp (M.contains (logic (.introSet r))) t

theorem replacement {x y : Nat} (h : T.proves (.imp (.eq x y) (.imp p q)))
    (a : M.Has (.eq x y)) (b : M.Has p) : M.Has q :=
  (M.has_imp _ _).mp ((M.has_imp _ _).mp (M.contains h) a) b

private theorem repl_at {x y z w : Nat} {p q p' q' : Formula}
    (tx : x ≠ w) (ty : y ≠ w) (h : Ren (update id x y) id p q)
    (a : Ren (update id w z) id p p') (b : Ren (update id w z) id q q') :
    T.proves (.imp (.eq x y) (.imp p' q')) := by
  have s : Ren (update id w z) id (.eq x y) (.eq x y) := by
    simpa [tx,ty] using (Ren.eq (x := x) (y := y) (f := update id w z) (g := id))
  have i : Ren (update id w z) id (.imp p q) (.imp p' q') := .neg (.and a (.neg b))
  exact mp (gen (logic (.replace h)) w) (logic (.spec (.neg (.and s (.neg i)))))

theorem eq_first {x y z : Nat} (t : M.Has (.eq x y)) (h : M.Has (.eq x z)) :
    M.Has (.eq y z) := by
  let w := x+y+1
  have tx : x ≠ w := by unfold w; omega
  have ty : y ≠ w := by unfold w; omega
  apply M.replacement _ t h
  apply repl_at (p := .eq x w) (q := .eq y w) (z := z) tx ty
  · simpa [tx.symm] using (Ren.eq (f := update id x y) (g := id) (x := x) (y := w))
  · simpa [tx] using (Ren.eq (f := update id w z) (g := id) (x := x) (y := w))
  · simpa [ty] using (Ren.eq (f := update id w z) (g := id) (x := y) (y := w))

theorem equiv : Equivalence (fun x y => M.Has (.eq x y)) := by
  have ref (x : Nat) := M.contains (logic (.refl x))
  have sym {x y : Nat} (h : M.Has (.eq x y)) := M.eq_first h (ref x)
  exact ⟨ref,fun h => sym h,fun h t => M.eq_first (sym h) t⟩

theorem rel_first {x y z r : Nat} (t : M.Has (.eq x y)) (h : M.Has (.rel r x z)) :
    M.Has (.rel r y z) := by
  let w := x+y+1
  have tx : x ≠ w := by unfold w; omega
  have ty : y ≠ w := by unfold w; omega
  apply M.replacement _ t h
  apply repl_at (p := .rel r x w) (q := .rel r y w) (z := z) tx ty
  · simpa [tx.symm] using (Ren.rel (r := r) (f := update id x y) (g := id) (x := x) (y := w))
  · simpa [tx] using (Ren.rel (r := r) (f := update id w z) (g := id) (x := x) (y := w))
  · simpa [ty] using (Ren.rel (r := r) (f := update id w z) (g := id) (x := y) (y := w))

theorem rel_second {x y z r : Nat} (t : M.Has (.eq x y)) (h : M.Has (.rel r z x)) :
    M.Has (.rel r z y) := by
  let w := x+y+1
  have tx : x ≠ w := by unfold w; omega
  have ty : y ≠ w := by unfold w; omega
  apply M.replacement _ t h
  apply repl_at (p := .rel r w x) (q := .rel r w y) (z := z) tx ty
  · simpa [tx.symm] using (Ren.rel (r := r) (f := update id x y) (g := id) (x := w) (y := x))
  · simpa [tx] using (Ren.rel (r := r) (f := update id w z) (g := id) (x := w) (y := x))
  · simpa [ty] using (Ren.rel (r := r) (f := update id w z) (g := id) (x := w) (y := y))

theorem mem_first {x y X : Nat} (t : M.Has (.eq x y)) (h : M.Has (.mem x X)) :
    M.Has (.mem y X) := by
  apply M.replacement _ t h
  apply logic
  apply Logical.replace
  simpa using (Ren.mem (f := update id x y) (g := id) (x := x) (X := X))

def eqv : Setoid Nat := ⟨_, M.equiv⟩
abbrev Dom := Quotient M.eqv
def num : Nat → M.Dom := Quotient.mk M.eqv
def symb (r : Nat) : M.Dom → M.Dom → Prop :=
  Quotient.lift₂ (fun x y => M.Has (.rel r x y)) fun _ _ _ _ h k =>
    propext ⟨fun t => M.rel_second k (M.rel_first h t),
      fun t => M.rel_second (M.equiv.symm k) (M.rel_first (M.equiv.symm h) t)⟩
def set (X : Nat) : M.Dom → Prop :=
  Quotient.lift (fun x => M.Has (.mem x X)) fun _ _ h =>
    propext ⟨M.mem_first h,M.mem_first (M.equiv.symm h)⟩
def domain (A : M.Dom → Prop) := ∃ X, M.set X = A
theorem onto : Surjective M.num := Quotient.mk_surjective
theorem admits (X : Nat) : M.domain (M.set X) := ⟨X,rfl⟩

end Diagram
end OneY.PairPTO.ACA.Second.Theory
