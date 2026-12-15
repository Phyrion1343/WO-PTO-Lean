import OneYTruth.BareGap.Relay

/-! Invocation, including the common endpoint case at the final slot. -/
namespace OmegaY.PTO.Gap.Comp.Plane
open OmegaY.Keys Function OneY.PairPTO.Ribbon
variable {r N m L i j : ℕ}
open Aux
variable {D n k : ℕ}
namespace Kit

variable {T : Kit D r m} {w u z : T.State} {x y c : Dot (r+1) m}
  {f g : Dot (r+1) m → Dot (r+1) m}
  {p q : F 0 r 3} {v v' : Store 0 r 3 (Dot (r+1) m)}
  {d : Bool} {t t' : Tag 0 r 3 (Dot (r+1) m)} {M : Mode 0 r (Dot (r+1) m)}
  {l : Fin r} {a : Aux.Keys 0 (Dot (r+1) m)} {b : Input 0 r 3 (Dot (r+1) m)}
  {price : Grade r m}

theorem cheap (ph : T.Physical w x t) (h : level t ≤ D) :
    (fee w true t).Before (fee w false t) := by
  have e (n) (l : n ≤ D) : index D n true < index D n false := by
    change (index D n true).val < (index D n false).val
    simp [index,span,tick]; omega
  cases t with
  | imp M | all M =>
    cases M with
    | outer => exact Nat.lt_succ_self _
    | localAt l a =>
      exact Or.inr ⟨rfl,w.inside _ (ph.1.1 0).1 (e _ h)⟩
  | query l a =>
    apply Or.inr
    refine ⟨rfl,w.inside _ (ph.1 0).1 ?_⟩
    change span D - 1 < span D
    unfold span
    omega
  | _ => exact Nat.lt_succ_self _

variable [WellFoundedLT (Dot (r+1) m)]
theorem Holds.consume (h : T.Holds w d t) (en : T.Enabled w t) :
    ∃ u f, Flow w u f (fee w d t) ∧ World.Rebase T.B.W w u f ∧
      T.Consume u (T.Holds u) d (t.map f) := by
  obtain ⟨x,s,_,e,a,m,g⟩ := h.2.2.2 en
  obtain ⟨u,f,c,eq,y,body,_⟩ := cut T.pos s e
  refine ⟨u,f,c,⟨c.toEmbed,eq,y.le.trans e.lt.le⟩,?_⟩
  have h := good_iff.mp g _ _ body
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


theorem Holds.send (h : T.Holds w false t) (a : T.Holds w true t) : T.Win w := by
  have en := a.2.2.1 rfl
  obtain ⟨_,_,p,_⟩ := a.2.2.2 en
  obtain ⟨u,f,e,r,next⟩ := h.consume en
  apply r.raise
  apply next
  apply positive e a (cheap p a.1)
  cases t with
  | query i t =>
    exact (e.armed (l:=i) (a:=t 0) a.2.1 (.inr ⟨rfl,le_rfl⟩)).mpr en
  | _ => trivial

theorem Holds.take (h : T.Holds w true t) :
    ∃ u f, Flow w u f (fee w true t) ∧ World.Rebase T.B.W w u f ∧
      T.Consume u (T.Holds u) true (t.map f) :=
  h.consume (h.2.2.1 rfl)

theorem Holds.finish (h : T.Holds w true .empty) : T.Win w := by
  obtain ⟨u,f,_,r,next⟩ := h.take
  exact r.raise next

theorem Holds.external {n} (h : T.Holds w true (.member n .outside)) : n ∈ w.tickets := by
  obtain ⟨u,f,_,r,next⟩ := h.take
  rw [r.eq]
  exact next


theorem push (e : Flow w u f (.top i)) (l : cap D ≤ i) :
    T.data.Push w u (ren 0 r 3 f) := by
  refine ⟨fun h => e.ready h,?_⟩
  intro v d p a h
  change T.Holds u d (label (Mode.map f .outer) (Store.map f v) p)
  rw [e.toEmbed.label (M := .outer) trivial a p]
  exact all e h l

theorem form (e : Flow w u f (.top i))
    (ok : Ready w w.b v) (a : T.Holds w d (label .outer v p))
    (lt : (fee w d (label .outer v p)).Before (.top i)) :
    T.Holds u d (label .outer (Store.map f v) p) := by
  have eq := e.toEmbed.label (M := .outer) trivial ok p
  exact eq.symm ▸ transfer e a lt

theorem invoke (ok : T.data.ok w v) (a : T.data.has w d v p)
    (b : T.data.demand w d v p) : T.data.win w := by
  change Ready w w.b v at ok
  change T.Holds w d (label .outer v p) at a
  have lt (d) (v : Store 0 r 3 (Dot (r+1) m)) (t : F 0 r 3)
      (l : t.shape.depth < p.shape.depth) :
      (fee w d (label .outer v t)).Before (.top (4*p.shape.depth)) := by
    have h := public_lt w d v t
    cases e : fee w d (label .outer v t) with
    | top j =>
        rw [e] at h
        change j < guard t at h
        change j < _
        unfold guard at h
        omega
    | _ => trivial
  cases d with
  | false => exact a.send b
  | true =>
    cases p with
    | atom => exact False.elim b
    | imp p q =>
      obtain ⟨u,f,e,rebase,h⟩ := a.take
      exact rebase.raise (h (form e ok b.1 (lt _ _ _ (Nat.lt_succ_of_le (le_max_left _ _))))
        (form e ok b.2 (lt _ _ _ (Nat.lt_succ_of_le (le_max_right _ _)))))
    | all s i p =>
      obtain ⟨u,f,e,rebase,h⟩ := a.take
      obtain ⟨z,l,k⟩ := b
      have n := e.live le_rfl (fun x hx lt => u.below _ (e.sites _ hx lt).mem) l
      have t := form e (ok.write l i) k (lt _ _ _ (Nat.lt_succ_self _))
      rw [Store.write] at t
      exact rebase.raise (h _ n t)

end Kit

end OmegaY.PTO.Gap.Comp.Plane
