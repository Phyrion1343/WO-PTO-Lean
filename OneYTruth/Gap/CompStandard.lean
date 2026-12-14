import OneYTruth.Gap.CompFrame

/-! Instantiating the finite signed proof interpreter and numerical
instructions. An external answer is recorded only at an endpoint
strictly below the endpoint of the question. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {v : Store K r m X}

theorem rules (T : Setup K r m D X) : Rules T.data where
  lower h l := T.fixed_lower _ l h
  sub h σ := Ready.sub h σ
  read h s i := h s i
  write h a i := Ready.write h a i
  atoms pay no := by
    obtain ⟨B,_,_,_,_,a⟩ := compatible pay no
    exact ⟨B,a⟩
  invoke := invoke
  alloc d p h e ok b a := T.lawOps.alloc d p h e ok
    (fun _ _ f => b _ _ (routePush f))
    (fun _ _ f => a _ _ (routePush f))

omit [WellFoundedLT X] in
theorem readNum {a : Atom K r m} {p} (h : NumAtom v a p) :
    evalAtom .outer v a = .bit p := by
  cases h with
  | bot => exact (Tag.bit_ne False id).symm
  | eq | test => rfl

def add (T : Setup K r m D X) (w : T.State) (n : ℕ) : T.State :=
  { w with tickets := insert n w.tickets }

omit [WellFoundedLT X] in
theorem add_ren (n) : World.Embed T.W w w.b (T.add w n) id := by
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
  obtain ⟨u,f,z,s,_,_⟩ := spawn_static e (T.fixed_lt (r+4) (Nat.lt_succ_self n)) 0
  have h := s.toFlow.extend (add_ren y) rfl
  obtain ⟨b,site,edge⟩ := s.pay
  have m : T.data.pay n (T.add u y) := ⟨b,(add_ren (w:=u) y).sites _
    site (u.below _ site.mem),edge⟩
  have step := branch y l (T.add u y) _ (h.push (show r+2 ≤ r+4 by omega)) rfl m
    (Set.mem_insert _ _)
  exact ⟨u.b,s.lt,by rw [s.eq]; exact step⟩

def numeric (T : Setup K r m D X) : Numeric T.data T.P where
  toRules := T.rules
  finite n w := T.Pay w (T.numBudget n)
  start := startFinite
  small i e := T.fixed_lower _ e i
  allocate d p h e ok b a := allocate d p h e (show r+2 ≤ r+3 by omega) ok
    (fun _ _ f => b _ _ (f.push (show r+2 ≤ r+3 by omega)))
    (fun _ _ f => a _ _ (f.push (show r+2 ≤ r+3 by omega)))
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
  fixed d p h e ok b a := T.lawOps.alloc d p h e ok
    (fun _ _ f => b _ _ (routePush f) rfl)
    (fun _ _ f => a _ _ (routePush f) rfl)
  ticket w x := x ∈ w.tickets
  save d p h e ok b a := T.lawOps.alloc d p h e ok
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

#print axioms numeric
end OmegaY.PTO.Gap.Comp.Setup
