import OneYTruth.Gap.Tickets

/-!
# Executing local instructions and extracting a bound

All states carry a finite validated store. Ordinary calls, reserve-backed
allocations, two-copy returns and garbage collection are the only internal
transitions. A challenge uses an actual external cell. The correctness
obligation on the compiler is a predicate on these states closed under one
dispatch, without an assumption that complete executions terminate.
-/
namespace OmegaY.PTO.Gap.Heap.State
open OmegaY.Keys OneY.PairPTO.Calibration Ordinal
open OmegaY.PTO.Gap.Heap.Append
variable {K L r : ℕ} {X : Type} [LinearOrder X] {W : Bands K r X}
  {s t : State W L} {x : ℕ}

/-- A block of several new cells may include no new external answers.
The control instructions below are allowed to forget arbitrary garbage. -/
inductive Internal (s : State W L) : State W L → Prop
  | call (c : s.Control) (g : Fin s.n → X)
      (a : Reflected W s.p g c.atSlot c.band c.key s.endpt) :
      Internal s ⟨s.n,s.H,g,s.p c.atSlot,s.ok.move a,a.below⟩
  | alloc (c : s.Control) (g : Fin s.n → X)
      (a : Reflected W s.p g c.atSlot c.band c.key s.endpt)
      (v : Cell K L (Fin s.n)) (no : ∀ x, v.op ≠ .external x)
      (j : ℕ) (q : Template K s.n) (e y : X)
      (ok : Valid W (install s.H v j q) (addresses g e y))
      (bd : ∀ z, addresses g e y z < s.p c.atSlot) :
      Internal s ⟨_,_,_,_,ok,bd⟩
  | both (t : State W L) (g h : Fin s.n → X) (c : Fin s.n)
      (o : Overlay W s.H g h c) (merged : Merge W s.H g h t.H t.p)
      (smaller : t.endpt < s.endpt) : Internal s t
  | restrict (t : State W L)
      (keep : ∀ z, ∃ w, t.p z = s.p w ∧ (t.H z).place t.p = (s.H w).place s.p)
      (smaller : t.endpt < s.endpt) : Internal s t

theorem Internal.law (a : Internal s t) :
    t.tickets ⊆ s.tickets ∧ t.endpt < s.endpt := by
  cases a with
  | call c g a => exact ⟨Set.Subset.rfl,s.bd _⟩
  | alloc c g a v no j q e y ok bd =>
    refine ⟨?_,s.bd _⟩
    intro x h
    exact ((install_answers s.H v j q x).mp h).resolve_right (no x)
  | both _ _ _ _ _ merged smaller =>
    exact ⟨fun x h => (merged.tickets x).mp h,smaller⟩
  | restrict _ keep smaller =>
    refine ⟨?_,smaller⟩
    rintro x ⟨z,hz⟩
    obtain ⟨w,_,eq⟩ := keep z
    exact ⟨w,(congrArg Cell.op eq).symm.trans hz⟩

/-- Ordinary internal allocation is executable, not just a rule about
postulated fresh locations. -/
theorem Internal.build (strong : Strong W) (c : s.Control) {g : Fin s.n → X}
    (a : Reflected W s.p g c.atSlot c.band c.key s.endpt)
    (v : Cell K L (Fin s.n)) (no : ∀ x, v.op ≠ .external x)
    (j : ℕ) (q : Template K s.n) (cheap : Earlier j (eval q g) c.band c.key)
    (legal : Monotone (fun i => eval q g i))
    (low : ∀ l ∈ v.env, Earlier l.band (eval l.key s.p) c.band c.key)
    (haveRefs : Available W v s.p s.endpt) :
    ∃ t, Internal s t ∧ t.endpt = s.p c.atSlot ∧
      ∃ y, (t.H y).op = v.op ∧ W.R j (eval q g) (t.p y) t.endpt := by
  obtain ⟨e,y,ok,bd,_,use,_⟩ := Append.allocate strong s.ok c.edge a cheap legal low haveRefs
  refine ⟨_,.alloc c g a v no j q e y ok bd,rfl,Fin.last (s.n+1),?_,?_⟩
  · dsimp only [install]
    rw [Append.last]
    rfl
  · dsimp only [addresses]
    rw [last_addr]
    exact use

/-- The premise of this rule is local. The current question need not
refer to the most recent answer. -/
def Question (s : State W L) (x : ℕ) : Prop :=
  (∃ z, (s.H z).op = .external x ∧ (s.H z).ty = .external x ∧
    ∃ j q, W.R j q (s.p z) s.endpt) ∧ ∃ c : s.Control, 0 < c.band

variable {P : ℕ → ℕ → Prop}

/-- The local invariant may existentially hide program counters, frames
and instruction-specific parameters. It has no access to answer history. -/
structure Program (W : Bands K r X) (L : ℕ) (P : ℕ → ℕ → Prop) where
  live : State W L → Prop
  entry : ∀ x, ∃ s, Issue (blank W L) x s ∧ live s
  dispatch : ∀ s, live s →
    (∃ t, Internal s t ∧ live t) ∨
    ∃ x, Question s x ∧ ∀ y, P y x → ∃ t, Issue s y t ∧ live t

def Program.machine (D : Program W L P) : Challenge.Machine P X (State W L) where
  safe := D.live
  tickets := tickets
  endpoint := endpt
  fuel _ := 0
  initial x s := Issue (blank W L) x s ∧ D.live s
  step s t := Internal s t ∧ D.live t
  ask s x := Question s x ∧ ∀ y, P y x → ∃ t, Issue s y t ∧ D.live t
  reply s _ y t := Issue s y t ∧ D.live t
  start := D.entry
  entry := by
    rintro x s ⟨i,h⟩
    refine ⟨h,?_⟩
    have empty : (blank W L).tickets = ∅ := by ext z; simp [tickets,blank,reserve]
    simp [i.exactSet,empty]
  progress := fun {s} => D.dispatch s
  internal := fun _ h => ⟨h.2,h.1.law.1,.inl h.1.law.2⟩
  reads := by
    rintro s x _ ⟨⟨⟨z,h,_⟩,_⟩,_⟩
    exact ⟨z,h⟩
  available := fun _ a => a.2
  accept := fun _ _ _ h => ⟨h.2,h.1.exactSet.subset,h.1.lower⟩

theorem Program.bound [IsWellOrder ℕ P] [WellFoundedLT X] (D : Program W L P) :
    type P ≤ typeLT X := D.machine.bound

def Translates (K : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∃ L r : ℕ, ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] (W : Bands K (r+2) X),
    Strong W → Nonempty (Program W L P)

theorem Translates.realizes (a : Translates K P) : ∃ r, Challenge.Realizes K r P := by
  obtain ⟨L,r,h⟩ := a
  refine ⟨r+1,?_⟩
  intro X o w W strong
  obtain ⟨D⟩ := h X W strong
  exact ⟨_,⟨D.machine⟩⟩

/-- Compiler obligations phrased in terms of the concrete heap transitions.
The lower bound is still a separate assumption about object-level proofs. -/
theorem comparison {B : Type} (C : ℕ → Calculus B) (G : ℕ → Set B)
    (lower : ∀ n, ∃ i P, Proven (C i) (G i) P ∧ b (n+2) ≤ P.otp)
    (compile : ∀ i P, Proven (C i) (G i) P → ∃ d, Translates d P.lt) :
    (⨆ i, woPTO (C i) (G i)) = omegaType := by
  apply Challenge.supremum C G lower
  intro i P h
  obtain ⟨d,a⟩ := compile i P h
  exact ⟨d,a.realizes⟩

#print axioms Internal.law
#print axioms Internal.build
#print axioms Program.machine
#print axioms Program.bound
#print axioms comparison
end OmegaY.PTO.Gap.Heap.State
