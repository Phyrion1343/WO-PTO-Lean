import OneYTruth.BareGap.Reserve

/-! Refill a finite chain after receiving a number. The old prefix is
fixed. Incoming edges to the endpoint are retained at every new site. -/
namespace OmegaY.PTO.Gap.Comp.Static
open Aux Function OmegaY.Keys
variable {D n i j k : ℕ} {X : Type} [LinearOrder X]
namespace Stage
variable {T : Stage D X} {w u z : T.State} {c x y : X} {f g : X → X}

theorem Chain.incoming (a : T.Chain w i n w.b)
    (b : World.Embed T.W w w.b u id) (x : X)
    (h : ∀ z, w.Site z → T.Edge i z w.b → T.Edge i z x) : T.Chain u i n x := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨z,s,e,k⟩ := a
    exact ⟨z,b.sites z s e.lt,h z s e,k.map b e.lt s.mem⟩

theorem Chain.change (a : T.Chain w i n w.b)
    (b : World.Embed T.W w w.b u id) (eq : u.b = w.b) : T.Chain u i n u.b :=
  a.incoming b _ fun z _ e => by rw [eq]; exact e

theorem Pay.change (a : T.Pay w i n)
    (b : World.Embed T.W w w.b u id) (eq : u.b = w.b) : T.Pay u i n := by
  rcases a with a|⟨x,s,e⟩
  · exact .inl (a.change b eq)
  exact .inr ⟨x,b.sites _ s e.lt,by rw [eq]; exact e⟩

theorem refill (control : T.Edge (i+1) w.b y) (n : ℕ) :
    ∃ u, World.Rebase T.W w u id ∧ u.b = w.b ∧ T.Chain u i n u.b := by
  induction n with
  | zero =>
    obtain ⟨u,b,e,_⟩ := World.anchors T.W w ∅ (by simp)
    exact ⟨u,b,e,by trivial⟩
  | succ n ih =>
    obtain ⟨u,b,e,p⟩ := ih
    rw [← e] at control
    obtain ⟨f,h⟩ := Allocation.slots control (.inl (Nat.lt_succ_self i))
      (control.less (Nat.lt_succ_self i)) (support _) u.below 2
    obtain ⟨z,t⟩ := World.extend T.W u (f 0) (fun _ => f 1)
      (fun _ a => h.after _ a _) (h.mono (by decide))
      (fun a b l => (not_lt_of_ge (by omega : b ≤ a) l).elim)
      (fun _ => (T.W.valid (h.toCut _)).2.2)
    have k : World.Rebase T.W w z id := ⟨b.toEmbed.follow t.toEmbed,b.eq.trans t.eq,
      (t.same.trans e).le⟩
    refine ⟨z,k,t.same.trans e,f 0,t.reserve,?_,?_⟩
    · rw [t.same]; exact h.toCut _
    exact p.incoming t.toEmbed _ (fun a s m => h.capture _ _ a s.mem (support _) m _)

structure Spawn (T : Stage D X) (w u : T.State) (f : X → X) (i n : ℕ) (x : X) :
    Prop extends Flow T w u f i where
  eq : w.tickets = u.tickets
  lt : u.b < w.b
  new : x ∈ u.ord
  after : ∀ a ∈ w.points, f a < x
  edge : T.Edge (i-1) x u.b
  pay : T.Pay u i n
  stored : ∀ z g, World.Future T.W u x z g →
    T.Flow w z (g ∘ f) i ∧ T.Pay z i n

theorem install (pos : 0 < i) (step : T.Flow w u f i) (eq : w.tickets = u.tickets)
    (ctr : T.Edge i u.b w.b) (rest : T.Chain u i (n+1) u.b) :
    ∃ z x, T.Spawn w z f i n x := by
  have l : i - 1 < i := by omega
  obtain ⟨a,h⟩ := Allocation.slots ctr (.inl l) (ctr.less l) (support _) u.below 2
  obtain ⟨s,b⟩ := World.extend T.W u (a 0) (fun _ => a 1)
    (fun _ m => h.after _ m _) (h.mono (by decide))
    (fun c d p => (not_lt_of_ge (by omega : d ≤ c) p).elim)
    (fun _ => (T.W.valid (h.toCut _)).2.2)
  have old (x) (m : x ∈ w.points) : f x ∈ u.points :=
    step.points _ (by rwa [World.below_iff])
  have prior (x) (m : x ∈ w.points) : f x < a 1 := h.after _ (old x m) _
  have saved : T.Chain s i (n+1) (a 1) :=
    rest.incoming b.toEmbed _ fun y r e => h.capture _ _ _ r.mem (support _) e _
  have e := step.extend b.toEmbed b.same
  refine ⟨s,a 1,e,eq.trans b.eq,b.same.trans_lt ctr.lt,b.new,prior,?_,
    .inl (rest.change b.toEmbed b.same),?_⟩
  · rw [b.same]; exact h.toCut _
  intro z g u'
  refine ⟨⟨e.toEmbed.chain u'.toEmbed prior,?_⟩,.inl (saved.future u')⟩
  intro j l x r ed
  have key := h.capture _ _ _ (old _ r.mem) (support _) (step.ends _ l _ r ed) 1
  have m : f x ∈ s.low (a 1) := World.mem_low.mpr ⟨b.point (old _ r.mem),prior _ r.mem⟩
  have g' := u'.edge _ _ _ m (support _) key
  rw [high_move] at g'
  exact g'

theorem spawn (pos : 0 < i) (e : T.Pay w i (n+1)) :
    ∃ u f x, T.Spawn w u f i n x := by
  rcases e with ⟨a,s,c,t⟩|⟨a,s,c⟩
  · obtain ⟨u,f,b⟩ := World.copy T.W s c
    obtain ⟨z,x,h⟩ := install pos (copy_flow b) b.eq (b.endpoint.symm ▸ c) (t.future b.body)
    exact ⟨z,f,x,h⟩
  obtain ⟨u,f,b⟩ := World.copy T.W s c
  have ctr : T.Edge (i+1) u.b w.b := by rw [b.endpoint]; exact c
  obtain ⟨v,r,e,p⟩ := refill ctr (n+1)
  obtain ⟨z,x,h⟩ := install pos (((copy_flow b).down (Nat.le_succ i)).extend r.toEmbed e)
    (b.eq.trans r.eq) (by rw [e]; exact ctr.less (Nat.lt_succ_self _)) p
  exact ⟨z,f,x,h⟩

#print axioms spawn
end Stage
end OmegaY.PTO.Gap.Comp.Static
