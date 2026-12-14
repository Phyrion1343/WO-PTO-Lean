import OneYTruth.Gap.CompFee

/-! At a losing endpoint, dynamic transfers keep a smaller slot of
the current ordinal available for both uses of the installed record. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u z : T.State} {a b x : X} {f g : X → X}
  {v : Store K r m X} {d : Bool} {p q : F K r m} {s : Kind}

structure Path (T : Setup K r m D X) (w u : T.State) (f : X → X) :
    Prop extends World.Embed T.W w w.b u f where
  val : ∀ {v d p}, Ready w w.b v → T.data.has w d v p → T.data.has u d (Store.map f v) p

theorem Path.trans (h : T.Path w u f) (l : T.Path u z g) : T.Path w z (g ∘ f) :=
  ⟨h.toEmbed.follow l.toEmbed,fun ok val => by
    rw [← Store.compose]
    exact l.val (h.ready ok) (h.val ok val)⟩

theorem Path.name (h : T.Path w u f) {y : Arg (Real K r m X) X s}
    (l : Live w w.b s y) : Live u u.b s (next f s y) :=
  h.live le_rfl (fun _ m lt => u.below _ (h.sites _ m lt).mem) l

omit [WellFoundedLT X] in
theorem path_ord (h : World.Embed T.W w w.b u f) (o : a ∈ w.ord) : f a ∈ u.ord :=
  h.ord _ o (w.below _ (World.ordinal o).mem)

theorem Flow.path {price : Prices.Price K X} (h : T.Flow w u f price)
    (l : r+2 ≤ (ofLex price).1) : T.Path w u f :=
  ⟨h.toEmbed,fun ok val => (h.push l).has ok val⟩

structure Debit (T : Setup K r m D X) (n : ℕ) (w : T.State) (a : X) : Prop where
  ord : a ∈ w.ord
  pay : T.Pay w (T.fee w a (n+1))
  room : n+1 ≤ Prices.width D
  loss : ¬T.Win w

namespace Debit

omit [WellFoundedLT X] in
theorem lower (h : T.Debit n w a) (l : j ≤ n) : T.Debit j w a := by
  refine ⟨h.ord,?_,le_trans (Nat.succ_le_succ l) h.room,h.loss⟩
  obtain ⟨x,s,e⟩ := h.pay
  have lt := fee_bound h.ord h.room e
  rcases l.lt_or_eq with l|rfl
  · exact ⟨x,s,e.less (T.dyn_lt _ _ _ (present_ord h.ord) (Nat.succ_lt_succ l) h.room)
      (fee_fit h.ord s lt _)⟩
  exact ⟨x,s,e⟩

omit [WellFoundedLT X] in
theorem reset (h : T.Debit n w a) (o : b ∈ w.ord) (l : b < a)
    (r : j+1 ≤ Prices.width D) : T.Debit j w b := by
  obtain ⟨x,s,e⟩ := h.pay
  exact ⟨o,⟨x,s,e.less (fee_earlier h.ord o l _ _)
    (fee_fit o s (l.trans (fee_bound h.ord h.room e)) _)⟩,r,h.loss⟩

theorem create (h : T.Debit (n+1) w a) (d : Bool) (t : Tag K r m X)
    (live : ∀ u f x, T.Spawn w u f (T.fee w a (n+1+1)) (T.fee u (f a) (n+1)) x →
      T.Physical u x (t.map f))
    (done : ∀ u f, T.Win u → T.Consume u (T.Holds u) d (t.map f))
    (body : ∀ u f, T.Path w u f → T.Debit n u (f a) →
      T.Consume u (T.Holds u) d (t.map f))
    (next : ∀ u f, T.Flow w u f (T.fee w a (n+1+1)) → T.Debit n u (f a) →
      T.Holds u d (t.map f) → T.Win u) : False := by
  obtain ⟨u,f,x,e,key⟩ := spawn_fee h.pay h.ord (fee_less h.ord h.room) (extra d t)
  have cont {u : T.State} {f} (l : T.Flow w u f (T.fee w a (n+1+1)))
      (r : T.Pay u (T.fee u (f a) (n+1))) (no : ¬T.Win u) : T.Debit n u (f a) :=
    ⟨path_ord l.toEmbed h.ord,r,Nat.le_of_succ_le h.room,no⟩
  apply h.loss
  apply e.raise
  by_contra no
  apply no
  apply next u f e.toFlow (cont e.toFlow e.pay no)
  apply e.install le_rfl (live _ _ _ e) key
  intro z g b
  obtain ⟨l,r⟩ := e.feeBody h.ord b
  by_cases y : T.Win z
  · exact done _ _ y
  exact body z _ (l.path le_rfl) (cont l r y)


theorem unit (h : T.Debit (n+1) w a) (k : T.Holds w false .unit) : False := by
  apply h.create true .unit (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
  intro u f b _ val
  exact (b.all k le_rfl).send val (T.fixed_lt _ (show tick true < tick false by decide))

theorem build (h : T.Debit (n+1) w a) (ok : Ready w w.b v) (d : Bool) (p : F K r m)
    (call : Callable d p)
    (code : ∀ u f, T.Path w u f → T.Debit n u (f a) →
      T.data.demand u d (Store.map f v) p → T.Win u) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f a) ∧ T.data.has u d (Store.map f v) p := by
  by_contra no
  apply h.create d (label .outer v p) (fun _ _ _ s => s.ready (M:=.outer) ok trivial _)
  · intro u f win
    cases d with
    | false => exact fun _ => win
    | true =>
      cases p with
      | atom => exact False.elim call
      | imp => exact fun _ _ => win
      | all => exact fun _ _ _ => win
  · intro u f path low
    rw [← path.toEmbed.label (M:=.outer) trivial ok]
    have val := code u f path low
    cases d with
    | false => exact val
    | true =>
      cases p with
      | atom => exact False.elim call
      | imp => exact fun a b => val ⟨a,b⟩
      | all => exact fun a b c => val ⟨a,b,c⟩
  · intro u f flow pay val
    rw [← flow.toEmbed.label (M:=.outer) trivial ok] at val
    exact (no ⟨_,_,flow.path le_rfl,pay,val⟩).elim

theorem opened (a : T.Debit (n+1) w x) (ok : Ready w w.b v) (call : Callable true p)
    (k : T.data.has w false v p) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f x) ∧ T.data.demand u true (Store.map f v) p := by
  by_contra h
  obtain ⟨u,f,b,l,v⟩ := a.build ok true p call
    (fun _ _ b l d => (h ⟨_,_,b,l,d⟩).elim)
  exact l.loss (T.rules.invoke (b.ready ok) (b.val ok k) v)

theorem arrow (a : T.Debit (n+2) w x) (ok : Ready w w.b v) (h : T.data.has w true v (p.imp q)) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f x) ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u true (Store.map f v) q) := by
  by_contra no
  obtain ⟨u,f,b,l,y⟩ := a.build ok false p trivial (by
    intro u f b l arg
    have r : T.data.has u true (Store.map f v) p := arg
    obtain ⟨t,g,d,z,k⟩ := l.build (b.ready ok) false q trivial (by
      intro t g d z e
      change T.data.has t true (Store.map g (Store.map f v)) q at e
      rw [Store.compose] at e
      exact (no ⟨_,_,b.trans d,z,.inr e⟩).elim)
    exact z.loss (T.rules.invoke (d.ready (b.ready ok))
      (d.val (b.ready ok) (b.val ok h)) ⟨d.val (b.ready ok) r,k⟩) |>.elim)
  exact no ⟨u,f,b,l.lower (Nat.le_succ _),.inl y⟩

theorem inst (a : T.Debit (n+1) w x) (ok : Ready w w.b v) (h : T.data.has w true v (.all s i p))
    {y : Arg (Real K r m X) X s} (l : Live w w.b s y) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f x) ∧ T.data.has u true (Store.map f (put v s i y)) p := by
  by_contra no
  obtain ⟨u,f,b,q,k⟩ := a.build (ok.write l i) false p trivial (by
    intro u f b q val
    exact (no ⟨_,_,b,q,val⟩).elim)
  rw [Store.write] at k
  exact q.loss (T.rules.invoke (b.ready ok) (b.val ok h) ⟨_,b.name l,k⟩)

end Debit
end OmegaY.PTO.Gap.Comp.Setup
