import OneYTruth.BareGap.Allocate

/-! Run the bounded tableau and keep the ordinal slots when asking a numerical question. -/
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
open OneY.PairPTO.ACA
variable [WellFoundedLT (Dot (r+1) m)]
theorem startFinite (pay : T.data.pay 0 w) (n) : Budget w (cap D) n :=
  Budget.start pay n

def frame (T : Kit D r m) (w : T.State) : Frame 0 r 3 ℕ (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m) where
  eqN := Eq
  eqO := Eq
  lt := (· < ·)
  test := standard
  mem n y := T.Holds w true (.member n y)
  rel i t a := Monotone t ∧ T.Holds w true (.query i t a)

theorem compatible (e : T.data.pay 0 w) (h : ¬T.Win w) :
    ∃ B : Frame 0 r 3 ℕ (Real 0 r 3 (Dot (r+1) m)) (Dot (r+1) m), B.eqN = Eq ∧ B.eqO = Eq ∧ B.lt = (· < ·) ∧
      B.test = standard ∧ ∀ d v a, T.data.ok w v → T.data.has w d v (.atom a) →
        Claim.Signed d (B.atom v a) := by
  refine ⟨T.frame w,rfl,rfl,rfl,rfl,?_⟩
  have bit (d) (b : Prop) (a : T.Holds w d (.bit b)) : Claim.Signed d b := by
    cases d with
    | false =>
      intro hb
      rw [Tag.bit_eq b hb] at a
      exact h (unit (startFinite e 1) a)
    | true =>
      apply Claim.pos.mpr
      by_contra hb
      rw [Tag.bit_ne b hb] at a
      exact h a.finish
  have legal (t) : (T.frame w).legal t ↔ Monotone t :=
    ⟨fun p i j l => le_of_lt_or_eq (p i j l),fun p _ _ l => (p l).lt_or_eq⟩
  intro d v a _ k
  change T.Holds w d (evalAtom .outer v a) at k
  cases a with
  | bot =>
    cases d with
    | true => exact False.elim (h (Holds.finish k))
    | false => exact id
  | numEq i j | test _ i j | same i j | below i j => exact bit _ _ k
  | legal t =>
    rw [Frame.atom,legal]
    exact bit _ _ k
  | past t u =>
    rw [Frame.atom,legal]
    exact bit _ _ k
  | mem i j =>
    cases d with
    | true => exact k
    | false => exact fun l => h (Holds.send k l)
  | call i t a =>
    rw [evalAtom] at k
    split at k
    next ok =>
      cases d with
      | true => exact ⟨ok.1,k⟩
      | false => exact fun l => h (k.send l.2)
    next bad =>
      cases d with
      | true => exact False.elim (h k.finish)
      | false => exact fun l => bad ⟨l.1,trivial⟩

abbrev Route (T : Kit D r m) (w u : T.State) (f : (Dot (r+1) m) → (Dot (r+1) m)) := Flow w u f (.top (cap D+1))

theorem routePush (h : T.Route w u f) : T.data.Push w u (ren 0 r 3 f) :=
  push h (Nat.le_succ _)

theorem routeVal (h : T.Route w u f) (ok : Ready w w.b v)
    (l : T.data.has w d v p) : T.data.has u d (Store.map f v) p :=
  (routePush h).has ok l

def rules (T : Kit D r m) : Meter T.data where
  cap := D
  height := height
  lower h l := Budget.lower l h
  sub h σ := Ready.sub h σ
  read h s i := h s i
  write h a i := Ready.write h a i
  atoms pay no := by
    obtain ⟨B,_,_,_,_,a⟩ := compatible pay no
    exact ⟨B,a⟩
  invoke := invoke
  alloc d p h sz e ok b a := allocate d p h sz e (Nat.le_succ _) ok
    (fun _ _ f => b _ _ (routePush f))
    (fun _ _ f => a _ _ (routePush f))

omit [WellFoundedLT (Dot (r+1) m)] in
theorem readNum {a : Atom 0 r 3} {p} (h : NumAtom v a p) :
    evalAtom .outer v a = .bit p := by
  cases h with
  | bot => exact (Tag.bit_ne False id).symm
  | eq | test => rfl

def add (T : Kit D r m) (w : T.State) (n : ℕ) : T.State :=
  { w with tickets := insert n w.tickets }

omit [WellFoundedLT (Dot (r+1) m)] in
theorem add_ren (n) : World.Embed T.B.W w w.b (T.add w n) id := by
  refine ⟨w.boundary,Set.subset_insert _ _,fun _ a => World.lower a,fun _ _ _ _ h => h,
    fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => h,fun _ _ _ => rfl,?_⟩
  · exact fun _ h _ => ⟨⟨h.high,h.whole⟩,h.mem⟩
  · intro j t a b _ _ _ h
    rwa [World.move_id]

theorem ask {x : ℕ} (a : x ∈ w.tickets) (e : T.data.pay (n+1) w)
    (branch : ∀ y, T.P y x → ∀ u f, T.data.Push w u f →
      f.real .outside = .outside → T.data.pay n u → y ∈ u.tickets → T.Win u) :
    T.Win w := by
  apply Answer.ask x a
  intro y l
  obtain ⟨u,f,z,s⟩ := spawn T.pos (Nat.succ_pos (cap D)) e
  have h : T.Route w (T.add u y) f := by
    have e := s.toFlow
    refine ⟨⟨?_,e.back,e.num,e.line⟩,e.arms,e.backEnd,e.ends⟩
    exact e.toEmbed.follow (add_ren y)
  have m : T.data.pay n (T.add u y) := s.pay.change (add_ren y) rfl
  have step := branch y l (T.add u y) _ (routePush h) rfl m (Set.mem_insert _ _)
  exact ⟨u.b,s.lt,by rw [s.eq]; exact step⟩

def engine (T : Kit D r m) : Engine T.data T.P where
  toMeter := T.rules
  room := T.space
  finite n w := Budget w (cap D) n
  start := startFinite
  small i e := e.lower i
  allocate d p h sz e ok b a := allocate d p h sz e le_rfl ok
    (fun _ _ f => b _ _ (push f le_rfl))
    (fun _ _ f => a _ _ (push f le_rfl))
  num _ _ := trivial
  member := by
    intro w d v v' i j a b h l e
    change T.Holds w d (.member (v.num i) (v.real j)) at e
    rw [h,l] at e
    exact e
  yes := by
    intro w v a b h m _ pay l
    change T.Holds w false (evalAtom .outer v a) at l
    rw [readNum h,Tag.bit_eq b m] at l
    exact unit pay l
  no := by
    intro w v a b h m _ l
    change T.Holds w true (evalAtom .outer v a) at l
    rw [readNum h,Tag.bit_ne b m] at l
    exact l.finish
  outside := .outside
  ext _ := trivial
  fixed d p h sz e ok b a := allocate d p h sz e (Nat.le_succ _) ok
    (fun _ _ f => b _ _ (routePush f) rfl)
    (fun _ _ f => a _ _ (routePush f) rfl)
  ticket w x := x ∈ w.tickets
  save d p h sz e ok b a := allocate d p h sz e (Nat.le_succ _) ok
    (fun _ _ f => b _ _ (routePush f) rfl (fun _ h => f.tickets h))
    (fun _ _ f => a _ _ (routePush f) rfl (fun _ h => f.tickets h))
  readTicket := by
    intro w v i j _ h l
    change T.Holds w true (.member (v.num i) (v.real j)) at l
    rw [h] at l
    exact l.external
  issue := by
    intro w v i j _ h l e k
    change T.Holds w false (.member (v.num i) (v.real j)) at k
    rw [h] at k
    exact issue (startFinite e 1) l k
  ask := ask



end Kit

end OmegaY.PTO.Gap.Comp.Plane
