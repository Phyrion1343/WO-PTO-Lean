import OneYTruth.PairPTO.GeometricCode

/-!
# Extracting an infinite run from a descending sequence

This proof works directly with finite prefixes. In a descending sequence
the starting width eventually stabilizes, as does each successive branch
choice. No ordinal comparison or accessibility proof is used.
-/

namespace OneY.PairPTO
namespace KB

private theorem stable_nat (u : Nat → Nat) (h : ∀ i, u (i+1) ≤ u i) :
    ∃ i, ∃ N, ∀ j ≥ N, u j = i := by
  classical
  have e : ∃ i, ∃ j, u j = i := ⟨u 0, 0, rfl⟩
  obtain ⟨N, hn⟩ := Nat.find_spec e
  refine ⟨Nat.find e, N, ?_⟩
  intro j hj
  apply Nat.le_antisymm _ (Nat.find_min' e ⟨j, rfl⟩)
  exact (antitone_nat_of_succ_le h hj).trans hn.le

private theorem cancel_left (p q r : List Nat) :
    Before (p ++ q) (p ++ r) ↔ Before q r := by
  induction p with
  | nil => exact Iff.rfl
  | cons a p ih => simp [Before,ih]

private theorem heads {p q : List Nat} (h : Before p q) :
    p ≠ [] ∧ (q ≠ [] → p.getD 0 0 ≤ q.getD 0 0) := by
  cases p with
  | nil => exact (show False from h).elim
  | cons i p =>
    refine ⟨by simp, ?_⟩
    cases q with
    | nil => simp
    | cons j q =>
      intro _
      rcases h with l | ⟨e,_⟩
      · exact Nat.le_of_lt l
      · exact Nat.le_of_eq e

private def Stable (g : Nat → List Nat) (p : List Nat) :=
  ∃ N, ∀ j ≥ N, ∃ q, g j = p ++ q

private theorem stable_nil (g : Nat → List Nat) : Stable g [] :=
  ⟨0, fun i _ => ⟨g i, rfl⟩⟩

private theorem extend {g : Nat → List Nat} (h : ∀ i, Before (g (i+1)) (g i))
    {p : List Nat} (hp : Stable g p) : ∃ i, Stable g (p ++ [i]) := by
  obtain ⟨N, hN⟩ := hp
  let t := fun j => (g (N+j)).drop p.length
  have eq (j : Nat) : g (N+j) = p ++ t j := by
    obtain ⟨q, e⟩ := hN (N+j) (Nat.le_add_right _ _)
    simp [t, e]
  have ht (j : Nat) : Before (t (j+1)) (t j) := by
    apply (cancel_left p _ _).mp
    rw [← eq, ← eq]
    exact h _
  have nonempty (j : Nat) := (heads (ht j)).1
  obtain ⟨a,M,hM⟩ := stable_nat (fun j => (t (j+1)).getD 0 0)
    (fun j => (heads (ht (j+1))).2 (nonempty j))
  refine ⟨a,N+(M+1),?_⟩
  intro j hj
  have e : j = N + (j-N-1+1) := by omega
  rw [e,eq]
  have ha := hM (j-N-1) (by omega)
  have ne := nonempty (j-N-1)
  cases e₁ : t (j-N-1+1) with
  | nil => exact (ne e₁).elim
  | cons i r =>
    rw [e₁] at ha
    exact ⟨r, by simp [← ha, List.getD]⟩

private def At (g : Nat → List Nat) (k i : Nat) :=
  ∃ N, ∀ j ≥ N, (g j)[k]? = some i

private theorem at_end {g : Nat → List Nat} {p : List Nat} {i : Nat}
    (h : Stable g (p ++ [i])) : At g p.length i := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N, ?_⟩
  intro j hj
  obtain ⟨q,e⟩ := hN j hj
  rw [e, List.append_assoc, List.getElem?_append_right (by omega)]
  simp

private theorem unique_at {g : Nat → List Nat} {k i j : Nat}
    (h : At g k i) (h' : At g k j) : i = j := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  exact Option.some.inj ((hm _ (Nat.le_max_left m n)).symm.trans (hn _ (Nat.le_max_right m n)))

/-- Every coordinate of a strictly descending sequence eventually exists
and is constant. This is a single arithmetical predicate on the sequence. -/
theorem stabilize {g : Nat → List Nat} (h : ∀ i, Before (g (i+1)) (g i)) :
    ∃ f : Nat → Nat, ∀ k, ∃ N, ∀ j ≥ N, ∃ q, g j = (List.range k).map f ++ q := by
  classical
  have prefixes (k : Nat) : ∃ p : List Nat, p.length = k ∧ Stable g p := by
    induction k with
    | zero => exact ⟨[],rfl,stable_nil g⟩
    | succ k ih =>
      obtain ⟨p,l,hp⟩ := ih
      obtain ⟨i,hi⟩ := extend h hp
      exact ⟨p ++ [i], by simp [l], hi⟩
  have each (k : Nat) : ∃ i, At g k i := by
    obtain ⟨p,l,hp⟩ := prefixes k
    obtain ⟨i,hi⟩ := extend h hp
    exact ⟨i, l ▸ at_end hi⟩
  let f k := Nat.find (each k)
  refine ⟨f, ?_⟩
  intro k
  change Stable g ((List.range k).map f)
  induction k with
  | zero => exact stable_nil g
  | succ k ih =>
    obtain ⟨i,hi⟩ := extend h ih
    have e : i = f k := unique_at (by simpa using at_end hi) (Nat.find_spec (each k))
    simpa [List.range_succ, e] using hi

end KB

namespace KB.Branching
variable {X : Type} {R : X → X → Prop} (B : Branching R) (start : Nat → X)

theorem valid_prefix {x : X} {p q : List Nat} (h : B.valid x (p ++ q)) :
    B.valid x p := by
  induction p generalizing x with
  | nil => exact B.valid_nil x
  | cons i p ih =>
    simp only [List.cons_append, valid_cons] at h ⊢
    exact ⟨h.1, ih h.2⟩

def Branch (x : X) (f : Nat → Nat) : Prop :=
  ∀ k, B.valid x ((List.range k).map f)

theorem descent_iff :
    (∃ g : Nat → Nat, ∀ j, B.lt start (g (j+1)) (g j)) ↔
      ∃ n f, B.Branch (start n) f := by
  constructor
  · rintro ⟨g, hg⟩
    let w j := (B.read start (g j)).1
    have hw (j : Nat) : w (j+1) ≤ w j := by
      rcases hg j with l | ⟨e,_⟩
      · exact l.le
      · exact e.le
    obtain ⟨n,N,hn⟩ := stable_nat w hw
    have eq (j : Nat) := hn (N+j) (Nat.le_add_right _ _)
    let v j := (B.read start (g (N+j))).2
    have hv (j : Nat) : Before (v (j+1)) (v j) := by
      rcases hg (N+j) with l | ⟨_,l⟩
      · change w (N+(j+1)) < w (N+j) at l
        rw [eq, eq] at l
        exact (Nat.lt_irrefl _ l).elim
      · exact l
    obtain ⟨f, hf⟩ := stabilize hv
    refine ⟨n, f, ?_⟩
    intro k
    obtain ⟨M,hM⟩ := hf k
    obtain ⟨q,hq⟩ := hM M le_rfl
    apply B.valid_prefix (q := q)
    rw [← hq, ← eq M]
    exact B.legal_read start (g (N+M))
  · rintro ⟨n,f,h⟩
    let p (k : Nat) : B.Node (start n) := ⟨_,h k⟩
    refine ⟨fun k => B.write start n (p k),fun k =>
      (B.lt_write start n (p (k+1)) (p k)).mpr ?_⟩
    change Before ((List.range (k+1)).map f) ((List.range k).map f)
    rw [List.range_succ,List.map_append]
    simpa only [List.append_nil] using
      (cancel_left ((List.range k).map f) ([k].map f) []).mpr trivial

theorem runs_iff {x : X} :
    (∃ f, B.Branch x f) ↔ (∃ b : Nat → X, b 0 = x ∧ ∀ j, R (b (j+1)) (b j)) := by
  let exec (p : List Nat) := p.foldl B.next x
  have valid_end (p : List Nat) (i : Nat) :
      B.valid x (p ++ [i]) ↔ B.valid x p ∧ B.enabled (exec p) i := by
    unfold exec
    induction p generalizing x with
    | nil => simp
    | cons j p ih => simp only [List.cons_append,valid_cons,List.foldl_cons,ih,and_assoc]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun j => exec ((List.range j).map f),rfl,?_⟩
    intro j
    have valid := h (j+1)
    rw [List.range_succ,List.map_append,List.map_singleton] at valid
    have hi := ((valid_end _ _).mp valid).2
    simp only [exec,List.range_succ,List.map_append,List.map_singleton,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    exact B.step hi
  · rintro ⟨b,h₀,h⟩
    classical
    have e (j : Nat) := B.steps.mp (h j)
    let f j := Nat.find (e j)
    refine ⟨f,fun k => ?_⟩
    suffices B.valid x ((List.range k).map f) ∧ exec ((List.range k).map f) = b k from
      this.1
    induction k with
    | zero => exact ⟨B.valid_nil _, h₀.symm⟩
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,valid_end,ih.2]
      have hf : B.enabled (b k) (f k) ∧ B.next (b k) (f k) = b (k+1) := Nat.find_spec (e k)
      refine ⟨⟨ih.1,hf.1⟩,?_⟩
      unfold exec
      rw [List.foldl_append]
      exact (congrArg (fun y => B.next y (f k)) ih.2).trans hf.2

end KB.Branching

theorem geom_descent_iff (s : Nat) :
    (∃ g : Nat → Nat, ∀ j, geomComparator s (g (j+1)) (g j)) ↔
      ∃ n f, ∀ k, (Scripts.branch s).valid (start n) ((List.range k).map f) :=
  (Scripts.branch s).descent_iff start

theorem geom_runs_iff (s : Nat) :
    (∃ g : Nat → Nat, ∀ j, geomComparator s (g (j+1)) (g j)) ↔
    ∃ n, ∃ b : Nat → Nat × Scores, b 0 = start n ∧ ∀ j, R s (b (j+1)) (b j) :=
  (geom_descent_iff s).trans (exists_congr fun _ => (Scripts.branch s).runs_iff)

#print axioms geom_descent_iff
#print axioms geom_runs_iff

end OneY.PairPTO
