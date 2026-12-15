import OneYTruth.BareGap.Contract

/-! Transport and invocation for the bounded language. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]
namespace Stage
variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}
variable {p q : F 0 0 0} {v v' : Store 0 0 0 X} {d : Bool} {t t' : Tag 0 0 0 X}

omit [LinearOrder X] in
theorem cheaper : fee true t < fee false t := Nat.lt_succ_self _
variable [WellFoundedLT X]
theorem Holds.consume (h : T.Holds w d t) :
    ∃ u f, T.Flow w u f (fee d t) ∧ World.Rebase T.W w u f ∧
      T.Consume u (T.Holds u) d (t.map f) := by
  obtain ⟨x,s,_,_,e,a,m,g⟩ := h
  obtain ⟨u,f,c⟩ := World.copy T.W s e
  refine ⟨u,f,copy_flow c,c.toRebase,?_⟩
  have h := good_iff.mp g _ _ c.body
  have hy := m.map f
  generalize a.map f = aa at h hy
  generalize t.map f = tt at hy ⊢
  cases d with
  | false => exact fun a => h (a.cast hy.symm)
  | true =>
    cases hy with
    | atom => exact h
    | imp eq =>
      intro A B
      exact h (A.cast ((show Agree _ _ _ from fun s i a =>
        eq _ _ (.inl a)).symm.label _)) (B.cast ((show Agree _ _ _ from fun s i a =>
        eq _ _ (.inr a)).symm.label _))
    | all eq =>
      exact fun z a b => h z a (b.cast ((eq.write z).symm.label _))

theorem Holds.send (h : T.Holds w false t) (a : T.Holds w true t)
    (lt : fee true t < fee false t) : T.Win w := by
  obtain ⟨u,f,e,r,next⟩ := h.consume
  exact r.raise (next (e.transport a lt))

theorem Holds.finish (h : T.Holds w true .empty) : T.Win w := by
  obtain ⟨u,f,_,r,next⟩ := h.consume
  exact r.raise next

theorem Holds.external {n} (h : T.Holds w true (.member n .outside)) : n ∈ w.tickets := by
  obtain ⟨u,f,_,r,next⟩ := h.consume
  rw [r.eq]
  exact next

theorem Flow.form {price : ℕ} (e : T.Flow w u f price)
    (ok : Ready w w.b v) (a : T.Holds w d (label .outer v p))
    (lt : fee d (label .outer v p) < price) :
    T.Holds u d (label .outer (Store.map f v) p) := by
  have eq := e.toEmbed.label (M := .outer) trivial ok p
  exact eq.symm ▸ e.transport a lt

theorem invoke (ok : T.data.ok w v) (a : T.data.has w d v p)
    (b : T.data.demand w d v p) : T.data.win w := by
  change Ready w w.b v at ok
  change T.Holds w d (label .outer v p) at a
  cases d with
  | false =>
    exact a.send b cheaper
  | true =>
    cases p with
    | atom => exact False.elim b
    | imp p q =>
      obtain ⟨u,f,e,rebase,h⟩ := a.consume
      have lt (d) (t : F 0 0 0) (l : t.shape.depth ≤ max p.shape.depth q.shape.depth) :
          fee d (label .outer v t) < fee true (label .outer v (.imp p q)) := by
        rw [fee,fee,label_level,label_level]
        change 4*t.shape.depth + tick d < 4*(max p.shape.depth q.shape.depth+1) + tick true
        cases d <;> simp [tick] <;> omega
      exact rebase.raise (h (e.form ok b.1 (lt _ _ (le_max_left _ _)))
        (e.form ok b.2 (lt _ _ (le_max_right _ _))))
    | all s i p =>
      obtain ⟨u,f,e,rebase,h⟩ := a.consume
      obtain ⟨z,l,k⟩ := b
      have n := e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) l
      have l' : fee false (label .outer (put v s i z) p) <
          fee true (label .outer v (.all s i p)) := by
        rw [fee,fee,label_level,label_level]
        change 4*p.shape.depth + 1 < 4*(p.shape.depth+1) + 0
        omega
      have t := e.form (ok.write l i) k l'
      rw [Store.write] at t
      exact rebase.raise (h _ n t)

#print axioms invoke
end Stage
end OmegaY.PTO.Gap.Comp.Static
