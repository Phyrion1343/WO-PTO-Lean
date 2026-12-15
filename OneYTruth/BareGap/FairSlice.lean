import OneYTruth.BareGap.EdgeLimit

/-! One stage simultaneously realizes all requested positive edges on a finite domain. -/
namespace OneY.PairPTO.Ribbon
open Source (Request schedule fair)
variable {r m t l i j : ℕ} {x y z a b c u : Dot r m}

variable {N : ℕ} {s : Finset (Dot r m)}

def Seen (N t : ℕ) (s : Finset (Dot r m)) :=
  (∀ x ∈ s, x.Alive t) ∧
  (∀ a ∈ s, ∀ x ∈ s, ∀ y ∈ s, ∀ i, Line i a x y → Linked t i a x y) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ i j, j < N → Bar i j x y → Fixed t i j x y)

theorem Seen.later (h : Seen N t s) (u : t ≤ l) : Seen N l s :=
  ⟨fun _ b => (h.1 _ b).mono u,
    fun _ a _ b _ c _ e => (h.2.1 _ a _ b _ c _ e).later u,
    fun _ a _ b _ _ k e => (h.2.2 _ a _ b _ _ k e).later u⟩

theorem eventually_all {α : Type} [Fintype α] (P : α → ℕ → Prop)
    (h : ∀ a, ∃ t, P a t) (m : ∀ a t l, t ≤ l → P a t → P a l) :
    ∃ t, ∀ a, P a t := by
  classical
  choose k p using h
  exact ⟨Finset.univ.sup k,fun a => m a _ _
    (Finset.le_sup (f:=k) (Finset.mem_univ a)) (p a)⟩

theorem slice (s : Finset (Dot r m)) (N : ℕ) : ∃ t, Seen N t s := by
  classical
  obtain ⟨b,h⟩ := eventually_all (fun x : s => fun t => x.val.Alive t)
    (fun a => a.val.born) (fun _ _ _ p q => q.mono p)
  obtain ⟨l,f⟩ := eventually_all
    (fun z : s × s × s × Fin r => fun t =>
      Line z.2.2.2.val z.1.val z.2.1.val z.2.2.1.val →
        Linked t z.2.2.2.val z.1.val z.2.1.val z.2.2.1.val) (by
      intro z
      by_cases a : Line z.2.2.2.val z.1.val z.2.1.val z.2.2.1.val
      · obtain ⟨t,p⟩ := a; exact ⟨t,fun _ => p⟩
      exact ⟨0,fun g => (a g).elim⟩) (fun _ _ _ p q e => (q e).later p)
  obtain ⟨v,g⟩ := eventually_all
    (fun z : s × s × Fin r × Fin N => fun t =>
      Bar z.2.2.1.val z.2.2.2.val z.1.val z.2.1.val →
        Fixed t z.2.2.1.val z.2.2.2.val z.1.val z.2.1.val) (by
      intro z
      by_cases a : Bar z.2.2.1.val z.2.2.2.val z.1.val z.2.1.val
      · obtain ⟨t,p⟩ := a; exact ⟨t,fun _ => p⟩
      exact ⟨0,fun a' => (a a').elim⟩) (fun _ _ _ p q e => (q e).later p)
  refine ⟨b+l+v,fun x p => (h ⟨x,p⟩).mono (by omega),?_,?_⟩
  · intro a ha x hx y hy i e
    exact (f (⟨a,ha⟩,⟨x,hx⟩,⟨y,hy⟩,⟨i,e.shape.1⟩) e).later (by omega)
  intro x hx y hy i j hj e
  have hi : i < r := by obtain ⟨_,k,_⟩ := e; exact k
  exact (g (⟨x,hx⟩,⟨y,hy⟩,⟨i,hi⟩,⟨j,hj⟩) e).later (by omega)

def req (i : ℕ) (x y : Dot r m) : Request := ⟨i,0,x.name,y.name⟩

structure Event (t i : ℕ) (x y : Dot r m) : Prop where
  now : schedule t = req i x y
  ok : (stage r m t).Allowed (req i x y)

theorem fire {N : ℕ} (s : Finset (Dot r m)) (pay : Bar i j c u) :
    ∃ t, Seen N t (insert u s) ∧ Fixed t i j c u ∧ Event t i c u := by
  obtain ⟨l,p⟩ := pay
  obtain ⟨k,h⟩ := slice (insert u s) N
  obtain ⟨t,m,e⟩ := fair (req i c u) (l+k)
  have g := p.later (show l ≤ t by omega)
  refine ⟨t,h.later (by omega),g,e,lt_at g.2.1 g.2.2.1 g.2.2.2.1,g.1,?_⟩
  have w := g.2.2.2.2
  change (if i = 0 then 1 else 0) < (stage _ _ t).D i (c.atCol t) (u.atCol t)
  split <;> omega

end OneY.PairPTO.Ribbon
