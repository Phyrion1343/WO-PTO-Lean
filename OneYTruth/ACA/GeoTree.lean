import OneYTruth.ACA.GeoChoice

/-!
# The KB equivalence over an arbitrary arithmetic Henkin model

All tree laws below are first-order statements about finite nodes.
A node is a natural number coding a root width and a legal finite
script, the empty script included. A child extends the script by one
round certificate. The state is the finite table after the script.

Given a failed progressive predicate, take the least root width whose
subtree contains a failure. At any active node take a failing child
with least last digit. Its entire left exterior already satisfies the
predicate. This invariant is arithmetical, so the construction yields
one internal run, including at nonstandard times.
-/
namespace OneY.PairPTO.ACA.Geo

variable {N : Type} [LinearOrder N] [Zero N]

/-- Finite tree properties. Neither the branch principle nor any
well-foundedness clause occurs here. -/
structure Tree (N : Type) [LinearOrder N] where
  root : N → N
  sub : N → N → Prop
  child : N → N → Prop
  digit : N → N
  lt : N → N → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  cover : ∀ x, ∃ n, sub (root n) x
  roots : ∀ {n y}, lt y (root n) → sub (root n) y ∨ ∃ m, m < n ∧ sub (root m) y
  split : ∀ {p x}, sub p x → x = p ∨ ∃ q, child p q ∧ sub q x
  before : ∀ {p q}, child p q → lt q p
  siblings : ∀ {p q y}, child p q → sub p y → lt y q →
    sub q y ∨ ∃ t, child p t ∧ digit t < digit q ∧ sub t y

/-- The one-step state equations. The state and script sorts are both
coded as numbers. Unused state codes have no effect on reachable runs. -/
structure Machine (N : Type) [LinearOrder N] extends Tree N where
  start : N → N
  step : N → N → Prop
  state : N → N
  begin_at : ∀ n, state (root n) = start n
  sound : ∀ {p q}, child p q → step (state p) (state q)
  complete : ∀ p z, step (state p) z → ∃ q, child p q ∧ state q = z

structure Internal (M : Model N) (A : Machine N) : Prop where
  root : Fn M A.root
  sub : Bin M A.sub
  child : Bin M A.child
  digit : Fn M A.digit
  lt : Bin M A.lt
  state : Fn M A.state

def Terminates (M : Model N) (A : Machine N) : Prop :=
  ¬ ∃ n f, Fn M f ∧ f 0 = A.start n ∧ ∀ i, A.step (f i) (f (M.S i))

namespace Internal

variable {M : Model N} {A : Machine N} (d : Internal M A)
  {p : N → Prop} (hp : Ad M p)

private def Fails (A : Machine N) (p : N → Prop) (x : N) : Prop :=
  ∃ z, A.sub x z ∧ ¬ p z

private def Active (A : Machine N) (p : N → Prop) (x : N) : Prop :=
  Fails A p x ∧ ∀ z, A.lt z x → ¬ A.sub x z → p z

include d hp in
private theorem fails : Ad M (Fails A p) :=
  M.ex (p := fun x z => A.sub x z ∧ ¬ p z)
    (fun hx hz => (d.sub hx hz).and (hp.subst hz).neg)

include d hp in
private theorem active : Ad M (Active A p) :=
  (d.fails hp).and (M.all (p := fun x z => A.lt z x → ¬ A.sub x z → p z)
    (fun hx hz => (d.lt hz hx).imp ((d.sub hx hz).neg.imp (hp.subst hz))))

include d hp in
private theorem begin_active {a : N} (bad : ¬ p a) : ∃ n, Active A p (A.root n) := by
  obtain ⟨k,hk⟩ := A.cover a
  obtain ⟨n,hn,low⟩ := M.least ((d.fails hp).subst d.root) ⟨k,a,hk,bad⟩
  refine ⟨n,hn,fun z lt out => ?_⟩
  rcases A.roots lt with inside | ⟨m,mn,h⟩
  · exact (out inside).elim
  · exact Classical.byContradiction fun b => (not_le_of_gt mn) (low m ⟨z,h,b⟩)

include d hp in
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
    (fun hi hq => (d.child (M.K x) hq).and
      (((d.fails hp).subst hq).and ((d.digit.comp hq).eq hi)))
  obtain ⟨q,cq,bq⟩ := someChild
  obtain ⟨i,⟨w,cw,bw,eq⟩,low⟩ := M.least htest ⟨_,q,cq,bq,rfl⟩
  refine ⟨w,cw,bw,fun y yw out => ?_⟩
  by_cases b : A.sub x y
  · obtain ⟨t,ct,lt,hy⟩ := (A.siblings cw b yw).resolve_left out
    exact Classical.byContradiction fun bad =>
      (not_le_of_gt (lt.trans_eq eq)) (low _ ⟨t,ct,⟨y,hy,bad⟩,rfl⟩)
  · exact live.2 y (A.trans yw (A.before cw)) b

include d in
theorem ti_of_terminates (h : Terminates M A) : TI M A.lt := by
  intro p hP prog a
  by_contra b
  obtain ⟨n,g⟩ := d.begin_active hP b
  obtain ⟨f,hf,start,_,c⟩ := M.orbit (r := A.child) (d.active hP) d.child
    (d.next_active hP prog) g
  exact h ⟨n,_,d.state.comp hf,(congrArg A.state start).trans (A.begin_at n),
    fun i => A.sound (c i)⟩

include d in
theorem terminates_of_wo (h : WO M A.lt) : Terminates M A := by
  rintro ⟨n,f,hf,init,run⟩
  let p := fun z => A.state (M.right z) = f (M.left z)
  let r := fun z w => M.left w = M.S (M.left z) ∧ A.child (M.right z) (M.right w)
  have hl : Fn M M.left := M.left_fn
  have hr : Fn M M.right := M.right_fn
  have test : Ad M p := (d.state.comp hr).eq (hf.comp hl)
  have rel : Bin M r := fun hz hw =>
    ((hl.comp hw).eq (hl.comp hz).succ).and (d.child (hr.comp hz) (hr.comp hw))
  have step (z : N) (b : p z) : ∃ w, r z w ∧ p w := by
    obtain ⟨q,cq,hq⟩ := A.complete (M.right z) _ (by rw [show _ = _ from b]; exact run (M.left z))
    refine ⟨M.pair (M.S (M.left z)) q,?_⟩
    simp only [p,r,M.fst,M.snd,cq,hq,and_self]
  have h₀ : p (M.pair 0 (A.root n)) := by
    simp only [p,M.fst,M.snd,A.begin_at,init]
  obtain ⟨g,hg,_,_,t⟩ := M.orbit (r := r) test rel step h₀
  exact h ⟨_,hr.comp hg,fun i => A.before (t i).2⟩

include d in
theorem bridge : Terminates M A ↔ WO M A.lt :=
  ⟨fun h => (d.ti_of_terminates h).wo,d.terminates_of_wo⟩

include d in
theorem bridge_ti : Terminates M A ↔ TI M A.lt :=
  ⟨d.ti_of_terminates,fun h => d.terminates_of_wo h.wo⟩

end Internal

end OneY.PairPTO.ACA.Geo

#print axioms OneY.PairPTO.ACA.Geo.Internal.bridge_ti
#print axioms OneY.PairPTO.ACA.Geo.Internal.bridge
