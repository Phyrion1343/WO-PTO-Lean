import OneYTruth.Gap.CompFit

/-! Allocation and the two independent executions supported by a new
record. Both continuations work at the smaller payment. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n j : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x : X} {f g : X → X}
  {p q : Prices.Price K X} {v : Store K r m X} {d : Bool} {t : Tag K r m X}
  [WellFoundedLT X]

theorem Spawn.raise (a : T.Spawn w u f p q x) (h : T.Win u) : T.Win w :=
  by unfold Win; rw [a.eq]; exact Answer.raise h a.lt.le

theorem Spawn.install (a : T.Spawn w u f p q x) (high : r+2 ≤ (ofLex q).1)
    (atx : T.Physical u x (t.map f)) (key : T.anchor (extra d t) ∈ u.points)
    (code : ∀ v g, World.Future T.W u x v g →
      T.Consume v (T.Holds v) d (t.map (g ∘ f))) :
    T.Holds u d (t.map f) := by
  have s := World.ordinal a.new
  have l : T.charge u d (t.map f) < q :=
    Prod.Lex.lt_iff.mpr (.inl ((T.band _ _ _).trans_le high))
  obtain ⟨fit,sup⟩ := atx.fits (d:=d) s.toCut (by rwa [extra_map])
  refine ⟨_,s,atx,sup,a.edge.less l fit,_,Same.atom _,good_iff.mpr ?_⟩
  intro v g h
  rw [Tag.compose]
  exact code _ _ h

/-- Numerical, ordinary and private closures all use the same allocator.
The premise for the body is checked before the closure can be supplied
to its continuation. -/
theorem create (pay : T.Pay w (T.fixed j (n+1))) (high : r+2 ≤ j)
    (d : Bool) (t : Tag K r m X)
    (live : ∀ u f x, T.Spawn w u f (T.fixed j (n+1)) (T.fixed j n) x →
      T.Physical u x (t.map f))
    (body : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.Consume u (T.Holds u) d (t.map f))
    (next : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.Holds u d (t.map f) → T.Win u) : T.Win w := by
  obtain ⟨u,f,x,a,key,fixed⟩ := spawn_static pay (T.fixed_lt j (Nat.lt_succ_self n)) (extra d t)
  apply a.raise
  apply next u f a.toFlow a.pay
  apply a.install high (live _ _ _ a) (World.lower key)
  intro z g e
  obtain ⟨l,r⟩ := a.body fixed e
  exact body _ _ l r

theorem allocate (d : Bool) (p : F K r m) (callable : Callable d p)
    (pay : T.Pay w (T.fixed j (n+1))) (high : r+2 ≤ j) (ok : Ready w w.b v)
    (body : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.data.demand u d (Store.map f v) p → T.Win u)
    (next : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.data.has u d (Store.map f v) p → T.Win u) : T.Win w := by
  apply create pay high d (label .outer v p) (fun _ _ _ a => a.ready (M:=.outer) ok trivial _)
  · intro u f flow pay
    rw [← flow.toEmbed.label (M:=.outer) trivial ok]
    have h := body u f flow pay
    cases d with
    | false => exact h
    | true =>
      cases p with
      | atom => exact False.elim callable
      | imp => exact fun a b => h ⟨a,b⟩
      | all => exact fun a b c => h ⟨a,b,c⟩
  · intro u f flow pay val
    rw [← flow.toEmbed.label (M:=.outer) trivial ok] at val
    exact next u f flow pay val

theorem lawOps (T : Setup K r m D X) : T.LawOps := by
  have downgrade {w u : T.State} {f} {n}
      (h : T.Flow w u f (T.fixed (r+4) (n+1))) : T.Route w u f :=
    h.less (T.fixed_lt _ (Nat.zero_lt_succ _)).le
  constructor
  · intro w v n d p h e ok body next
    exact allocate d p h e (show r+2 ≤ r+4 by omega) ok
      (fun _ _ l => body _ _ (downgrade l)) (fun _ _ l => next _ _ (downgrade l))
  · intro w n e next
    obtain ⟨u,f,x,a,_,_⟩ := spawn_static e (T.fixed_lt (r+4) (Nat.lt_succ_self n)) 0
    exact a.raise (next _ _ (downgrade a.toFlow) a.pay _ a.new
      (fun _ h => a.after _ (World.ordinal h).mem))

theorem unit (pay : T.Pay w (T.numBudget 1)) (h : T.Holds w false .unit) : T.Win w := by
  have high : r+2 ≤ r+3 := by omega
  apply create pay high true .unit (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  intro u f a _ val
  exact (a.all h high).send val (T.fixed_lt _ (show tick true < tick false by decide))

theorem issue (pay : T.Pay w (T.numBudget 1)) (ticket : n ∈ w.tickets)
    (h : T.Holds w false (.member n .outside)) : T.Win w := by
  have high : r+2 ≤ r+3 := by omega
  apply create pay high true (.member n .outside) (fun _ _ _ _ => trivial)
  · exact fun _ _ a _ => a.tickets ticket
  intro u f a _ val
  exact (a.all h high).send val (T.fixed_lt _ (show tick true < tick false by decide))

end OmegaY.PTO.Gap.Comp.Setup
