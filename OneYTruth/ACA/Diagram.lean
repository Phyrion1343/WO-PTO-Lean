import OneYTruth.ACA.Generic

/-! The truth lemma for the directed system, before quotienting by equality. -/
namespace OneY.PairPTO.ACA.Generic
open Ordinal
variable {R : Rel} {V : Voc} {e : Ord} {A B C : Family} (g : Generic R e V)

def out (A : Family) : Prop := ∃ p ∈ g.G, A ∈ p.ctx
def yes (A : Family) : Prop := g.out (dual A)
def sat (p : Fml) (ρ : Env) : Prop := g.yes (instances V p ρ)

theorem both (a : g.out A) (b : g.out B) :
    ∃ p ∈ g.G, A ∈ p.ctx ∧ B ∈ p.ctx := by
  obtain ⟨p,h,u⟩ := a
  obtain ⟨q,j,v⟩ := b
  obtain ⟨t,f,i,k⟩ := g.dir p h q j
  exact ⟨t,f,Cond.contains i u,Cond.contains k v⟩

theorem opposite (p : Fml) (ρ : Env) :
    g.out (instances V p ρ) ↔ ¬g.sat p ρ := by
  constructor
  · intro l r
    obtain ⟨q,_,a,b⟩ := g.both l r
    exact q.no_pair (inst_good V p ρ).2 a b
  · intro h
    obtain ⟨q,i,m,_⟩ := g.full p ρ
    exact ⟨q,i,m.resolve_right (fun v => h ⟨q,i,v⟩)⟩

theorem sat_neg (p : Fml) (ρ : Env) : g.sat (.neg p) ρ ↔ ¬g.sat p ρ := by
  rw [← g.opposite]
  change g.out (dual (dual (instances V p ρ))) ↔ _
  rw [dual_dual]

theorem sat_and (p q : Fml) (ρ : Env) :
    g.sat (.and p q) ρ ↔ g.sat p ρ ∧ g.sat q ρ := by
  let A := instances V p ρ
  let B := instances V q ρ
  let D := instances V (.and p q) ρ
  let F := fun (σ : Env) (i : Nat) => if i = 0 then A σ else B σ
  have branch : ∀ (t : Fml) (j : Nat), j ≤ 1 → (∀ σ, F σ j = instances V t ρ σ) →
      g.sat (.and p q) ρ → g.sat t ρ := by
    intro t j hj eq h
    by_contra no
    obtain ⟨c,_,u,v⟩ := g.both h ((g.opposite t ρ).mpr no)
    apply c.bad
    have low := finite_low e (t.size*3)
    rw [Ordinal.natCast_mul, Nat.cast_ofNat] at low
    refine ⟨_,next_low low,fun σ => ?_⟩
    have mem : (Form.node false (fun i => i ≤ 1) (fun i => (F σ i).neg)) ∈ Seq c.ctx σ :=
      ⟨_,u,by simp [dual,instances,Fml.expand,Form.neg,F,A,B]⟩
    refine Der.disj mem hj (Order.lt_succ _) ?_
    rw [eq]
    exact (identity R (t.small V (σ ∘ ρ))).weaken
      (Set.insert_subset (Set.mem_insert_of_mem _ ⟨_,v,rfl⟩)
        (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
  refine ⟨fun h => ⟨branch p 0 (by decide) (fun _ => rfl) h,
    branch q 1 (by decide) (fun _ => rfl) h⟩,?_⟩
  rintro ⟨a,b⟩
  by_contra no
  obtain ⟨c,h,u,v⟩ := g.both a b
  obtain ⟨q',j,m⟩ := (g.opposite _ _).mpr no
  obtain ⟨r,_,l,t⟩ := g.dir c h q' j
  apply r.bad
  let k := max p.size q.size
  have low := finite_low e (k*3)
  rw [Ordinal.natCast_mul, Nat.cast_ofNat] at low
  refine ⟨_,next_low low,fun σ => ?_⟩
  have mem : Form.node true (fun i => i ≤ 1) (F σ) ∈ Seq r.ctx σ :=
    ⟨_,Cond.contains t m,rfl⟩
  refine .conj mem (fun _ _ => Order.lt_succ _) fun i _ => ?_
  have sm : Small k (F σ i) := by
    unfold F
    split
    · exact (p.small V (σ ∘ ρ)).mono (le_max_left _ _)
    · exact (q.small V (σ ∘ ρ)).mono (le_max_right _ _)
  have nm : (F σ i).neg ∈ Seq r.ctx σ := by
    unfold F
    split
    · exact ⟨_,Cond.contains l u,rfl⟩
    · exact ⟨_,Cond.contains l v,rfl⟩
  exact (identity R sm).weaken (Set.insert_subset_insert (Set.singleton_subset_iff.mpr nm))

theorem sat_ex (x : Nat) (p : Fml) (ρ : Env) :
    g.sat (.ex x p) ρ ↔ ∃ j, g.sat p (Function.update ρ x j) := by
  constructor
  · intro h
    obtain ⟨q,i,m,w⟩ := g.full (.ex x p) ρ
    have a := m.resolve_left (fun t => (g.opposite _ _).mp ⟨q,i,t⟩ h)
    obtain ⟨j,u⟩ := w x p rfl a
    exact ⟨j,q,i,u⟩
  · rintro ⟨j,a⟩
    by_contra no
    obtain ⟨c,_,u,v⟩ := g.both ((g.opposite _ _).mpr no) a
    apply c.bad
    have low := finite_low e (p.size*3)
    rw [Ordinal.natCast_mul, Nat.cast_ofNat] at low
    refine ⟨_,next_low low,fun σ => ?_⟩
    let F := fun i => p.expand V (Function.update (σ ∘ ρ) x i)
    have m : Form.node false (fun _ => True) F ∈ Seq c.ctx σ := ⟨_,u,rfl⟩
    have nm : (F (σ j)).neg ∈ Seq c.ctx σ :=
      ⟨_,v,congrArg Form.neg (inst_subst _ _ _ _ _ _)⟩
    refine .disj (i := σ j) m trivial (Order.lt_succ _) ?_
    exact (identity R (p.small V _)).weaken
      (Set.insert_subset_insert (Set.singleton_subset_iff.mpr nm))

def eqn (i j : Nat) : Prop := g.yes (fun σ => Form.truth (σ i = σ j))
def atom (r i j : Nat) : Prop := g.yes (fun σ => Form.truth (V r (σ i) (σ j)))
def mark (i : Nat) : Prop := g.yes (fun σ => Form.lit true (σ i))

theorem truth (p : Fml) (ρ : Env) : g.sat p ρ ↔ Fml.Pre g.eqn g.atom g.mark ρ p := by
  induction p generalizing ρ with
  | eq | rel | pred => rfl
  | neg p ih => exact (g.sat_neg p ρ).trans (not_congr (ih _))
  | and p q ih jh => exact (g.sat_and p q ρ).trans (and_congr (ih _) (jh _))
  | ex x p ih => exact (g.sat_ex x p ρ).trans (exists_congr fun _ => ih _)

theorem transfer_pure (p : Fml) (s : p.Pure) (h : ∀ ρ, p.Real V (fun _ => False) ρ)
    (ρ : Env) : g.sat p ρ := by
  by_contra no
  obtain ⟨c,_,m⟩ := (g.opposite _ _).mpr no
  exact c.bad ⟨_,finite_low e p.size,fun σ =>
    (p.true_der R s (h (σ ∘ ρ))).weaken (Set.singleton_subset_iff.mpr ⟨_,m,rfl⟩)⟩

end OneY.PairPTO.ACA.Generic
