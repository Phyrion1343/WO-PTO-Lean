import OneYTruth.BareGap.Issue

/-! A progressive predicate on one width fibre. A failing subtree with a label bound has a failing child with a strictly smaller bound. Adapted from ACA.GeoTree. -/
namespace OneY.PairPTO.ACA.Geo.Mixed
variable {N : Type} [LinearOrder N] [Zero N] {M : Geo.Model N} {d r : ℕ}


namespace Fibre
variable {A : Tree N} {p : N → Prop} {state : N → N} {step : N → N → Prop}
    {W : Ledger M d (r+1)} {B : Board N r}

structure Graph (A : Tree N) (M : Geo.Model N) (state : N → N) (step : N → N → Prop) : Prop where
  root : Fn M A.root
  sub : Bin M A.sub
  child : Bin M A.child
  digit : Fn M A.digit
  lt : Bin M A.lt
  stateFn : Fn M state
  sound : ∀ {p q}, A.child p q → step (state p) (state q)

variable (D : Graph A M state step) (hp : Ad M p)
private def Fails (A : Tree N) (p : N → Prop) (x : N) : Prop :=
  ∃ z, A.sub x z ∧ ¬ p z

private def Active (A : Tree N) (p : N → Prop) (x : N) : Prop :=
  Fails A p x ∧ ∀ z, A.lt z x → ¬ A.sub x z → p z

include D hp in
private theorem fails : Ad M (Fails A p) :=
  M.ex (p := fun x z => A.sub x z ∧ ¬ p z)
    (fun hx hz => (D.sub hx hz).and (hp.subst hz).neg)

include D hp in
private theorem active : Ad M (Active A p) :=
  (fails D hp).and (M.all (p := fun x z => A.lt z x → ¬ A.sub x z → p z)
    (fun hx hz => (D.lt hz hx).imp ((D.sub hx hz).neg.imp (hp.subst hz))))

include D hp in
private theorem begin_active {a : N} (bad : ¬ p a) : ∃ n, Active A p (A.root n) := by
  obtain ⟨k,hk⟩ := A.cover a
  obtain ⟨n,hn,low⟩ := M.least ((fails D hp).subst D.root) ⟨k,a,hk,bad⟩
  refine ⟨n,hn,fun z lt out => ?_⟩
  rcases A.roots lt with inside | ⟨m,mn,h⟩
  · exact (out inside).elim
  · exact Classical.byContradiction fun b => (not_le_of_gt mn) (low m ⟨z,h,b⟩)

include D hp in
private theorem next_active
    (prog : ∀ i, (∀ j, A.lt j i → p j) → p i) (x : N) (live : Active A p x) :
    ∃ q, A.child x q ∧ Active A p q := by
  have someChild : ∃ q, A.child x q ∧ Fails A p q := by
    by_contra h
    have ok : ∀ z, A.sub x z → z ≠ x → p z := by
      intro z b ne
      obtain ⟨q,hq,g⟩ := (A.split b).resolve_left ne
      exact Classical.byContradiction fun bad => h ⟨q,hq,z,g,bad⟩
    obtain ⟨z,sz,bad⟩ := live.1
    by_cases e : z = x
    · subst z
      exact bad (prog x fun y hy => by
        by_cases b : A.sub x y
        · have ne : y ≠ x := by
            intro eq
            subst y
            exact A.irrefl _ hy
          exact ok y b ne
        · exact live.2 y hy b)
    · exact bad (ok z sz e)
  let test := fun i => ∃ q, A.child x q ∧ Fails A p q ∧ A.digit q = i
  have htest : Ad M test := M.ex (p := fun i q => A.child x q ∧ Fails A p q ∧ A.digit q = i)
    (fun hi hq => (D.child (M.K x) hq).and
      (((fails D hp).subst hq).and ((D.digit.comp hq).eq hi)))
  obtain ⟨q,cq,bq⟩ := someChild
  obtain ⟨i,⟨w,cw,bw,eq⟩,low⟩ := M.least htest ⟨_,q,cq,bq,rfl⟩
  refine ⟨w,cw,bw,fun y yw out => ?_⟩
  by_cases b : A.sub x y
  · obtain ⟨t,ct,lt,hy⟩ := (A.siblings cw b yw).resolve_left out
    exact Classical.byContradiction fun bad =>
      (not_le_of_gt (lt.trans_eq eq)) (low _ ⟨t,ct,⟨y,hy,bad⟩,rfl⟩)
  · exact live.2 y (A.trans yw (A.before cw)) b


include D in
theorem induction (b : B.Internal M) (t : B.Rules M d step) (s : Start W)
    {cut : N → Prop} (dc : Ad M cut) {m : ℕ}
    (a : ∀ n x, A.sub (A.root n) x → cut x → B.Init (Start.numeral M m) (state (A.root n))) :
    ∀ p, Ad M p → (∀ i, cut i → (∀ j, cut j → A.lt j i → p j) → p i) →
      ∀ i, cut i → p i := by
  intro P h prog i ci
  by_contra bad
  let q := fun i => cut i → P i
  have dq : Ad M q := dc.imp h
  have grow : ∀ i, (∀ j, A.lt j i → q j) → q i :=
    fun i p h => prog i h (fun j l g => p j g l)
  obtain ⟨n,y⟩ := begin_active D dq (fun e => bad (e ci))
  obtain ⟨x,mx,no⟩ := y.1
  have first := s.live (a n x mx (Classical.byContradiction (fun neg =>
    no (fun b => (neg b).elim))))
  have adm : Ad M (fun l => ∀ j, Active A q j → ¬B.Live W (state j) l) :=
    M.all fun l j => ((active D dq).subst j).imp (b.live W (D.stateFn.comp j) l).neg
  refine W.ti _ adm ?_ s.p (A.root n) y first
  intro l ih j act live
  obtain ⟨k,c,g⟩ := next_active D dq grow j act
  obtain ⟨v,f,a⟩ := live.round t b (D.sound c)
  exact ih _ f _ g a

#print axioms induction
end Fibre

end OneY.PairPTO.ACA.Geo.Mixed
