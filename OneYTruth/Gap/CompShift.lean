import OneYTruth.Gap.CompDischarge

/-! Through an ordinary installation every previous label can be moved,
including labels that carry a hidden recursion stage. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}
variable [WellFoundedLT X]


structure Shift (T : Setup K r m D X) (w u : T.State) (f : X → X) : Prop
    extends World.Embed T.W w w.b u f where
  move : ∀ {d t}, T.Holds w d t → T.Holds u d (t.map f)

theorem Shift.trans (h : T.Shift w u f) (e : T.Shift u z g) :
    T.Shift w z (g ∘ f) := by
  refine ⟨h.toEmbed.follow e.toEmbed,?_⟩
  intro d t a
  rw [← Tag.compose]
  exact e.move (h.move a)

theorem Shift.at' (e : T.Shift w u f) (md : M.present w w.b) (ok : Ready w w.b v)
    (a : T.At w d M v p) : T.At u d (M.map f) (Store.map f v) p := by
  unfold At
  rw [e.toEmbed.label md ok]
  exact e.move a

theorem Shift.mode (e : T.Shift w u f) (md : M.present w w.b) :
    (M.map f).present u u.b := by
  cases M with
  | outer => trivial
  | localAt _ t =>
    exact ⟨fun j => ⟨e.ord _ (md.1 j).1 (md.1 j).2,
      u.below _ (World.ordinal (e.ord _ (md.1 j).1 (md.1 j).2)).mem⟩,
      (e.ordered md.1).mpr md.2⟩

theorem Shift.name (e : T.Shift w u f) {s : Kind} {x}
    (a : Live w w.b s (K:=K) (r:=r) (m:=m) x) : Live u u.b s (next f s x) :=
  e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) a

structure Lose (T : Setup K r m D X) (w : T.State) (n : ℕ) : Prop where
  pay : T.data.pay n w
  loss : ¬ T.Win w

theorem Lose.lower {k : ℕ} (a : T.Lose w n) (l : k ≤ n) : T.Lose w k :=
  ⟨T.rules.lower l a.pay,a.loss⟩

theorem Lose.step (l : T.Lose w (n+1)) (ok : Ready w w.b v)
    (md : M.present w w.b) (d) (p : F K r m) (call : Callable d p) :
    ∃ u f, T.Shift w u f ∧ T.Lose u n ∧
      (T.At u d (M.map f) (Store.map f v) p ∨
        (if d then T.Demand u (M.map f) (Store.map f v) p
         else T.At u true (M.map f) (Store.map f v) p)) := by
  by_contra no
  apply l.loss
  have hi : r+2 ≤ r+4 := by omega
  apply create (n:=n) (j:=r+4) l.pay hi d (label M v p)
    (fun _ _ _ a => a.ready ok md p)
  · intro u f h pay
    rw [← h.toEmbed.label md ok]
    have a : T.Shift w u f := ⟨h.toEmbed,fun v => h.all v hi⟩
    cases d
    · intro t
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr t⟩
    cases p with
    | atom => exact False.elim call
    | imp =>
      intro x y
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr ⟨x,y⟩⟩
    | all =>
      intro x y z
      by_contra loss
      exact no ⟨u,f,a,⟨pay,loss⟩,.inr ⟨x,y,z⟩⟩
  intro u f h pay t
  rw [← h.toEmbed.label md ok] at t
  by_contra loss
  exact no ⟨u,f,⟨h.toEmbed,fun v => h.all v hi⟩,⟨pay,loss⟩,.inl t⟩
end OmegaY.PTO.Gap.Comp.Setup
