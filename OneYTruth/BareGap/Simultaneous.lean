import OneYTruth.BareGap.FairCopy

/-! Static and dynamic reflection with the old prefix fixed. Use the numerical margin of two on band zero. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

variable {s : Finset (Dot r m)} {N k : ℕ} {f : Dot r m → Dot r m}

structure Reindex (s : Finset (Dot r m)) (N : ℕ) (c : Dot r m) (f : Dot r m → Dot r m) : Prop where
  mono : StrictMonoOn f (↑s : Set _)
  below : ∀ x ∈ s, f x < c
  fixed : ∀ x ∈ s, x < c → f x = x
  num : ∀ i j, j < N → ∀ x ∈ s, ∀ y ∈ s, Bar i j x y → Bar i j (f x) (f y)
  line : ∀ i, ∀ a ∈ s, ∀ x ∈ s, ∀ y ∈ s, Line i a x y → Line i (f a) (f x) (f y)

theorem Event.reindex (e : Event t i c u) (a : Seen N t (insert u s))
    (b : ∀ x ∈ s, x < u) : Reindex s N c e.map := by
  have p (x) (h : x ∈ s) := a.1 x (Finset.mem_insert_of_mem h)
  exact ⟨fun _ h _ g l => e.strict (p _ h) (p _ g) (b _ h) (b _ g) l,
    fun x h => e.left (p _ h) (b _ h),fun x h => e.same (p _ h) (b _ h),
    fun _ _ j _ hx _ hy u => e.num (a.2.2 _ (Finset.mem_insert_of_mem hx) _
      (Finset.mem_insert_of_mem hy) _ _ j u) (b _ hy),
    fun _ _ ha _ hx _ hy u => e.keep (a.2.1 _ (Finset.mem_insert_of_mem ha) _
      (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hy) _ u) (b _ hy)⟩

theorem bar_copy (N : ℕ) (b : ∀ x ∈ s, x < u) (e : Bar i j c u) :
    ∃ f, Reindex s N c f ∧
      (∀ l k, k < N → l < i ∨ l = i ∧ k < j → ∀ x ∈ s, Bar l k x u → Bar l k (f x) c) ∧
      (∀ l, l < i → ∀ a ∈ s, ∀ x ∈ s, Line l a x u → Line l (f a) (f x) c) := by
  obtain ⟨t,h,p,q⟩ := fire (N:=N) s e
  refine ⟨q.map,q.reindex h b,?_,?_⟩
  · intro l k n d x hx g
    apply q.across_num (h.2.2 x (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self ..) _ _ n g)
    rcases d with l|⟨rfl,v⟩
    · exact .inl l
    refine .inr ⟨rfl,?_⟩
    change k+2 ≤ (stage _ _ t).D l (c.atCol t) (u.atCol t) - 1
    have := p.2.2.2.2
    omega
  intro l d a ha x hx g
  exact q.across (h.2.1 a (Finset.mem_insert_of_mem ha) x (Finset.mem_insert_of_mem hx) _
    (Finset.mem_insert_self ..) _ g) (.inl d)

theorem line_copy (N : ℕ) (b : ∀ x ∈ s, x < u)
    (e : Line i a c u) (paid : Bar i 0 c u) :
    ∃ f, Reindex s N c f ∧
      (∀ l k, k < N → l < i → ∀ x ∈ s, Bar l k x u → Bar l k (f x) c) ∧
      (∀ l, ∀ z ∈ s, l < i ∨ l = i ∧ z < a → ∀ x ∈ s, Line l z x u → Line l (f z) (f x) c) := by
  obtain ⟨l,d⟩ := e
  obtain ⟨v,w⟩ := paid
  obtain ⟨o,h⟩ := slice (insert u s) N
  obtain ⟨t,mt,y⟩ := fair (req i c u) (o+v+l)
  have p := w.later (show v ≤ t by omega)
  have g := d.later (show l ≤ t by omega)
  have seen := h.later (show o ≤ t by omega)
  have q : Event t i c u := by
    refine ⟨y,lt_at p.2.1 p.2.2.1 p.2.2.2.1,p.1,?_⟩
    have := p.2.2.2.2
    change (if i = 0 then 1 else 0) < (stage _ _ t).D i (c.atCol t) (u.atCol t)
    split <;> omega
  refine ⟨q.map,q.reindex seen b,?_,?_⟩
  · intro l k n z x hx f
    exact q.across_num (seen.2.2 x (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_self ..)
      _ _ n f) (.inl z)
  intro l z hz p x hx f
  have e := seen.2.1 z (Finset.mem_insert_of_mem hz) x (Finset.mem_insert_of_mem hx) _
    (Finset.mem_insert_self ..) _ f
  apply q.across e
  rcases p with w|⟨rfl,k⟩
  · exact .inl w
  refine .inr ⟨rfl,?_⟩
  have v := (stage r m t).valid.valid
  have h := (v.layer e.1).strict_rows (e.2.2.2.2.last v e.1) (g.2.2.2.2.last v g.1)
    ((pos_lt e.2.1 g.2.1).mp k)
  unfold Score.row at h
  have := g.2.2.2.2.grade
  change _ ≤ (stage _ _ t).D l (c.atCol t) (u.atCol t) - 1
  omega

end OneY.PairPTO.Ribbon
