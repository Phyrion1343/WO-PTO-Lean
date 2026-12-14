import OneYTruth.Gap.Supremum

/-!
# Answer histories and external tickets (§6)

The machine rules refer only to the control state and the particular ticket
used by the current challenge. Neither the last answer nor the record of all
answers is required as input to these rules. History is a ghost variable in
the extraction of an ordinal bound.

Ordinary instructions may preserve the endpoint while decreasing a local
natural counter. Once such steps are removed, the bound uses the original
order of endpoints, with no ordinal factor for the counter.
-/
namespace OmegaY.PTO.Gap.Challenge
open Ordinal Relation OneY.PairPTO.Calibration

variable {A X S : Type} {P : A → A → Prop} [LinearOrder X]

/-- A local transition system. The ticket set records the external facts
anywhere in the state, including the environment of a captured continuation.
The state type need not itself record the history of answers. -/
structure Machine {A : Type} (P : A → A → Prop) (X S : Type) [LinearOrder X] where
  safe : S → Prop
  tickets : S → Set A
  endpoint : S → X
  fuel : S → ℕ
  initial : A → S → Prop
  step : S → S → Prop
  ask : S → A → Prop
  reply : S → A → A → S → Prop
  start : ∀ x, ∃ s, initial x s
  entry : ∀ {x s}, initial x s → safe s ∧ tickets s = {x}
  progress : ∀ {s}, safe s → (∃ t, step s t) ∨ ∃ u, ask s u
  internal : ∀ {s t}, safe s → step s t → safe t ∧ tickets t ⊆ tickets s ∧
    (endpoint t < endpoint s ∨ (endpoint t = endpoint s ∧ fuel t < fuel s))
  reads : ∀ {s u}, safe s → ask s u → u ∈ tickets s
  available : ∀ {s u}, safe s → ask s u → ∀ y, P y u → ∃ t, reply s u y t
  accept : ∀ {s u y t}, safe s → ask s u → P y u → reply s u y t →
    safe t ∧ tickets t ⊆ insert y (tickets s) ∧ endpoint t < endpoint s

namespace Machine
variable {M : Machine P X S} {s t : S} {x y u : A} {xs : List A}

/-- Executions filtered to strictly decreasing *answers*. The question
at an answer transition may have used a ticket older than x. -/
inductive Reached (M : Machine P X S) : S → A → List A → Prop
  | initial {s : S} {x : A} : M.initial x s → Reached M s x []
  | step {s t : S} {x : A} {xs : List A} : Reached M s x xs → M.step s t → Reached M t x xs
  | answer {s t : S} {x u y : A} {xs : List A} : Reached M s x xs → M.ask s u → P y x → P y u →
      M.reply s u y t → Reached M t y (x :: xs)

namespace Reached

theorem safe (h : M.Reached s x xs) : M.safe s := by
  induction h with
  | initial e => exact (M.entry e).1
  | step _ e ih => exact (M.internal ih e).1
  | answer _ a _ p r ih => exact (M.accept ih a p r).1

/-- A real source in the finite history for every visible ticket. This
argument uses no transitivity, no well-foundedness, and no persistence
assumption for tickets, so arbitrary deletion and duplication are allowed. -/
theorem source (h : M.Reached s x xs) : ∀ u ∈ M.tickets s, u ∈ x :: xs := by
  induction h with
  | initial e =>
    rw [(M.entry e).2]
    simp
  | step h e ih =>
    exact fun u hu => ih u ((M.internal h.safe e).2.1 hu)
  | answer h a _ p r ih =>
    intro u hu
    rcases (M.accept h.safe a p r).2.1 hu with l | l
    · exact List.mem_cons.mpr (.inl l)
    · exact List.mem_cons.mpr (.inr (ih _ l))

theorem sorted [IsTrans A P] (h : M.Reached s x xs) : List.Pairwise P (x :: xs) := by
  induction h with
  | initial => simp
  | step _ _ ih => exact ih
  | answer _ _ p _ _ ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact p
    exact _root_.trans p ((List.pairwise_cons.mp ih).1 _ ha)

theorem ticket_bound [IsTrans A P] (h : M.Reached s x xs) (ticket : u ∈ M.tickets s) :
    u = x ∨ P x u := by
  rcases List.mem_cons.mp (h.source u ticket) with e | hu
  · exact .inl e
  exact .inr ((List.pairwise_cons.mp h.sorted).1 _ hu)

/-- A question about an old ticket can always be answered below the most
recent answer. If the latter is minimum, the universal is vacuous. -/
theorem admissible [IsTrans A P] (h : M.Reached s x xs)
    (a : M.ask s u) (l : P y x) : P y u := by
  rcases h.ticket_bound (M.reads h.safe a) with rfl | p
  · exact l
  · exact _root_.trans l p

theorem respond [IsTrans A P] (h : M.Reached s x xs)
    (a : M.ask s u) (l : P y x) :
    ∃ t, M.reply s u y t ∧ M.Reached t y (x :: xs) ∧ M.endpoint t < M.endpoint s := by
  have p := h.admissible a l
  obtain ⟨t,r⟩ := M.available h.safe a y p
  exact ⟨t,r,.answer h a l p r,(M.accept h.safe a p r).2.2⟩

theorem follow (h : M.Reached s x xs) (e : ReflTransGen M.step s t) :
    M.Reached t x xs ∧ M.endpoint t ≤ M.endpoint s ∧ M.tickets t ⊆ M.tickets s := by
  induction e with
  | refl => exact ⟨h,le_rfl,Set.Subset.rfl⟩
  | tail _ step ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨_,sub,l⟩ := M.internal a.safe step
    have le := l.elim (fun u => u.le) (fun v => v.1.le)
    exact ⟨a.step step,le.trans b,sub.trans c⟩

/-- Collapse only the equal-endpoint part of a computation. The fuel
may be reset to any value after a genuine drop. -/
theorem next (h : M.Reached s x xs) :
    (∃ t, M.Reached t x xs ∧ M.endpoint t < M.endpoint s) ∨
    (∃ t u, M.Reached t x xs ∧ M.ask t u ∧ M.endpoint t = M.endpoint s) := by
  induction s using (InvImage.wf M.fuel Nat.lt_wfRel.wf).induction with
  | h s ih =>
    rcases M.progress h.safe with ⟨t,e⟩ | ⟨u,a⟩
    · rcases (M.internal h.safe e).2.2 with l | ⟨eq,lt⟩
      · exact .inl ⟨t,h.step e,l⟩
      · rw [← eq]
        exact ih t lt (h.step e)
    · exact .inr ⟨s,u,h,a,rfl⟩

end Reached

/-- Under well-foundedness of the endpoint order every safe internal path
has accessible continuation, uniformly in the initial fuel. -/
theorem accessible [WellFoundedLT X] (h : M.safe s) :
    Acc (fun t s => M.step s t) s := by
  let cost (s : S) := toLex (M.endpoint s,M.fuel s)
  induction s using (InvImage.wf cost wellFounded_lt).induction with
  | h s ih =>
    constructor
    intro t e
    obtain ⟨ok,_,lt⟩ := M.internal h e
    exact ih t (Prod.Lex.toLex_lt_toLex.mpr lt) ok

/-- A safe state admits a finite internal execution leading to a challenge. -/
theorem eventually_ask [WellFoundedLT X] (h : M.safe s) :
    ∃ t u, ReflTransGen M.step s t ∧ M.ask t u := by
  induction M.accessible h with
  | intro s _ ih =>
    rcases M.progress h with ⟨t,e⟩ | ⟨u,a⟩
    · obtain ⟨q,v,path,ask⟩ := ih t e (M.internal h e).1
      exact ⟨q,v,.head e path,ask⟩
    · exact ⟨s,u,.refl,a⟩

/-- One round of the protocol. The internal path and ticket are chosen
*before* quantifying over the smaller answer. In particular, a single
question works for all such answers. -/
theorem Reached.round [WellFoundedLT X] [IsTrans A P] (h : M.Reached s x xs) :
    ∃ t u, ReflTransGen M.step s t ∧ M.ask t u ∧ u ∈ x :: xs ∧
      ∀ y, P y x → ∃ q, M.reply t u y q ∧ M.Reached q y (x :: xs) ∧
        M.endpoint q < M.endpoint s := by
  obtain ⟨t,u,path,ask⟩ := M.eventually_ask h.safe
  obtain ⟨current,bound,_⟩ := h.follow path
  refine ⟨t,u,path,ask,current.source u (M.reads current.safe ask),?_⟩
  intro y l
  obtain ⟨q,r,e,d⟩ := current.respond ask l
  exact ⟨q,r,e,d.trans_le bound⟩

/-- The history argument also proves well-foundedness directly, without
a pre-existing well-order instance on the domain of the challenged relation. -/
theorem Reached.accessible [WellFoundedLT X] [IsTrans A P] (h : M.Reached s x xs) :
    Acc P x := by
  induction s using (InvImage.wf M.endpoint wellFounded_lt).induction generalizing x xs with
  | h s ih =>
    obtain ⟨_,_,_,_,_,next⟩ := h.round
    constructor
    intro y l
    obtain ⟨q,_,r,d⟩ := next y l
    exact ih q d r

theorem wellFounded (M : Machine P X S) [IsTrans A P] [WellFoundedLT X] :
    WellFounded P := by
  constructor
  intro x
  obtain ⟨s,e⟩ := M.start x
  exact (Reached.initial e).accessible

/-- The extraction itself needs only transitivity of the order being
challenged. The history is existentially hidden and need not be unique. -/
def run (M : Machine P X S) [IsTrans A P] : Gap.Run P X S where
  atPoint s x := ∃ xs, M.Reached s x xs
  rank := M.endpoint
  first x := by
    obtain ⟨s,e⟩ := M.start x
    exact ⟨s,[],.initial e⟩
  move := by
    rintro s x ⟨xs,h⟩
    rcases h.next with ⟨t,e,d⟩ | ⟨t,u,e,a,eq⟩
    · exact .inl ⟨t,⟨xs,e⟩,d⟩
    · right
      intro y l
      obtain ⟨z,_,r,d⟩ := e.respond a l
      exact ⟨z,⟨_,r⟩,d.trans_eq eq⟩

theorem bound (M : Machine P X S) [IsWellOrder A P] [WellFoundedLT X] :
    type P ≤ typeLT X := M.run.bound

end Machine

/-- Local machine obligations on the strong finite tables suffice. -/
def Realizes (k r : ℕ) (P : A → A → Prop) : Prop :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] (W : Bands k (r+1) X),
    Strong W → ∃ S : Type, Nonempty (Machine P X S)

variable {k r : ℕ}

theorem program [IsWellOrder A P] (m : Realizes k r P) : type P < b (k+1) := by
  apply of_program (K := k) (r := r)
  intro X o w W h
  obtain ⟨T,⟨M⟩⟩ := m X W h
  exact ⟨T,⟨M.run⟩⟩

theorem compiles {D : Presentation} (m : Realizes k r D.lt) : Compiles k r D := by
  letI : IsWellOrder ℕ D.lt := D.wo
  intro X o w W h
  obtain ⟨T,⟨M⟩⟩ := m X W h
  exact ⟨T,⟨M.run⟩⟩

theorem supremum {B : Type} (C : ℕ → Calculus B) (G : ℕ → Set B)
    (lower : ∀ n, ∃ i P, Proven (C i) (G i) P ∧ b (n+2) ≤ P.otp)
    (upper : ∀ i P, Proven (C i) (G i) P → ∃ d r, Realizes d r P.lt) :
    (⨆ i, woPTO (C i) (G i)) = omegaType := by
  apply sup_of_runs C G lower
  intro i P h
  obtain ⟨d,r,u⟩ := upper i P h
  exact ⟨d,r,compiles u⟩

/-- Fixed-arity form for the comparison with successive seeds. -/
theorem fixed {B : Type} (C : ℕ → Calculus B) (G : ℕ → Set B)
    (lower : ∀ n, ∃ P, Proven (C n) (G n) P ∧ Order.succ (b (n+2)) ≤ P.otp)
    (upper : ∀ n P, Proven (C n) (G n) P → ∃ r, Realizes (n+2) r P.lt) :
    (∀ n, b (n+2) < woPTO (C n) (G n) ∧ woPTO (C n) (G n) ≤ b (n+3)) ∧
    StrictMono (fun n => woPTO (C n) (G n)) ∧
    (∀ n, woPTO (C n) (G n) < omegaType) ∧
    (⨆ n, woPTO (C n) (G n)) = omegaType := by
  apply fixed_and_sup C G lower
  intro n P h
  obtain ⟨r,u⟩ := upper n P h
  exact ⟨r,compiles u⟩

#print axioms Machine.Reached.round
#print axioms Machine.wellFounded
#print axioms fixed
#print axioms Machine.Reached.source
#print axioms Machine.Reached.respond
#print axioms Machine.eventually_ask
#print axioms Machine.run
#print axioms compiles
#print axioms supremum
end OmegaY.PTO.Gap.Challenge
