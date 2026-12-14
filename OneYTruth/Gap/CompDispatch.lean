import OneYTruth.Gap.CompMove

/-! Ordinary calls on a copied argument environment. All captured names
are interpreted relative to the receiving closure's own prefix. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x c : X} {f : X → X}
  {p q : F K r m} {v z : Store K r m X} {M : Mode K r X}
  {d : Bool} {t l : Tag K r m X}

theorem cont_lt (s : T.Physical w x t)
    (lim : ∀ M v p q, t = .imp M v p q → M = .outer ∨
      max p.shape.depth q.shape.depth + 1 ≤ D)
    (univ : ∀ M v a i p, t = .all M v a i p → M = .outer ∨ p.shape.depth + 1 ≤ D) :
    T.charge w true t < T.charge w false t := by
  have basic : T.fixed 0 (tick true) < T.fixed 0 (tick false) := T.fixed_lt _ (by decide)
  have high (n : ℕ) : 4*n+tick true < 4*n+tick false := by simp [tick]
  cases t with
  | unit | empty | member => exact basic
  | query i t a =>
    exact T.dyn_lt _ _ _ s.1.expand (high _) (by simp [Prices.width,tick])
  | imp M v p q =>
    cases M with
    | outer => exact T.fixed_lt _ (high _)
    | localAt i t =>
      have l := (lim _ _ _ _ rfl).resolve_left (by simp)
      exact T.dyn_lt _ _ _ s.1.1.expand (high _) (by simp only [Prices.width,tick, Bool.false_eq_true, if_false]; omega)
  | all M v a i p =>
    cases M with
    | outer => exact T.fixed_lt _ (high _)
    | localAt j t =>
      have l := (univ _ _ _ _ _ rfl).resolve_left (by simp)
      exact T.dyn_lt _ _ _ s.1.1.expand (high _) (by simp only [Prices.width,tick, Bool.false_eq_true, if_false]; omega)

theorem ordinary_lt (s : T.Physical w x (label .outer v p)) :
    T.charge w true (label .outer v p) < T.charge w false (label .outer v p) := by
  apply cont_lt s
  · intro M v' p' q' h
    left
    cases p with
    | imp => exact (Tag.imp.inj h).1.symm
    | all => contradiction
    | atom a =>
      cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
        first | contradiction | split at h <;> contradiction
  · intro M v' a i p' h
    left
    cases p with
    | all => exact (Tag.all.inj h).1.symm
    | imp => contradiction
    | atom a =>
      cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
        first | contradiction | split at h <;> contradiction

variable [WellFoundedLT X]

theorem Holds.consume (h : T.Holds w d t) :
    ∃ u f, T.Flow w u f (T.charge w d t) ∧ World.Rebase T.W w u f ∧
      T.Consume u (T.Holds u) d (t.map f) := by
  obtain ⟨x,s,_,_,e,a,m,g⟩ := h
  obtain ⟨u,f,c⟩ := World.copy T.W s e
  refine ⟨u,f,copy_flow _ c,c.toRebase,?_⟩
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
    (lt : T.charge w true t < T.charge w false t) : T.Win w := by
  obtain ⟨u,f,e,r,next⟩ := h.consume
  exact r.raise (next (e.transport a lt))

theorem Holds.finish (h : T.Holds w true .empty) : T.Win w := by
  obtain ⟨u,f,_,r,next⟩ := h.consume
  exact r.raise next

theorem Holds.external {n} (h : T.Holds w true (.member n .outside)) : n ∈ w.tickets := by
  obtain ⟨u,f,_,r,next⟩ := h.consume
  rw [r.eq]
  exact next

theorem Flow.form {price : Prices.Price K X} (e : T.Flow w u f price)
    (ok : Ready w w.b v) (a : T.Holds w d (label .outer v p))
    (lt : T.charge w d (label .outer v p) < price) :
    T.Holds u d (label .outer (Store.map f v) p) := by
  have eq := e.toEmbed.label (M := .outer) trivial ok p
  exact eq.symm ▸ e.transport a lt

theorem invoke (ok : T.data.ok w v) (a : T.data.has w d v p)
    (b : T.data.demand w d v p) : T.data.win w := by
  change Ready w w.b v at ok
  change T.Holds w d (label .outer v p) at a
  cases d with
  | false =>
    apply a.send b
    obtain ⟨_,_,s,_⟩ := a
    exact ordinary_lt s
  | true =>
    cases p with
    | atom => exact False.elim b
    | imp p q =>
      obtain ⟨u,f,e,rebase,h⟩ := a.consume
      have lt (d) (t : F K r m) (l : t.shape.depth ≤ max p.shape.depth q.shape.depth) :
          T.charge w d (label .outer v t) < T.charge w true (label .outer v (.imp p q)) := by
        apply (T.public_lt _ _ _ _).trans
        apply T.fixed_lt
        simp only [tick,if_true]
        omega
      exact rebase.raise (h (e.form ok b.1 (lt _ _ (le_max_left _ _)))
        (e.form ok b.2 (lt _ _ (le_max_right _ _))))
    | all s i p =>
      obtain ⟨u,f,e,rebase,h⟩ := a.consume
      obtain ⟨z,l,k⟩ := b
      have n := e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) l
      have l' : T.charge w false (label .outer (put v s i z) p) <
          T.charge w true (label .outer v (.all s i p)) := by
        apply (T.public_lt _ _ _ _).trans
        apply T.fixed_lt
        simp [tick]; omega
      have t := e.form (ok.write l i) k l'
      rw [Store.write] at t
      exact rebase.raise (h _ n t)
end OmegaY.PTO.Gap.Comp.Setup
