import OneYTruth.ACA.Conditions

/-! A complete set of decisions on the arithmetic instances. Each
existential decision includes a witness when its negation is refuted. -/
namespace OneY.PairPTO.ACA
open Ordinal

variable {R : Rel} {V : Voc} {e : Ord} {A : Family}
abbrev Query := Σ p : Fml, Fin p.bound → Nat
def vals (q : Query) : Env := fun i => if h : i < q.1.bound then q.2 ⟨i,h⟩ else 0

theorem compress (p : Fml) (ρ : Env) :
    ∃ q : Query, q.1 = p ∧ ∀ i, i < p.bound → vals q i = ρ i :=
  ⟨⟨p,fun i => ρ i.val⟩,rfl,fun i h => by simp [vals,h]⟩

theorem inst_congr {p : Fml} {ρ τ : Env} (h : ∀ i, i < p.bound → ρ i = τ i) :
    instances V p ρ = instances V p τ :=
  funext fun σ => p.expand_agree V (fun i t => congrArg σ (h i t))

theorem inst_subst (V : Voc) (p : Fml) (ρ σ : Env) (x j : Nat) :
    instances V p (Function.update ρ x j) σ =
    p.expand V (Function.update (σ ∘ ρ) x (σ j)) := by
  rw [instances,Function.comp_update]

def settles (V : Voc) (p : Fml) (ρ : Env) (c : Cond R e) : Prop :=
  (instances V p ρ ∈ c.ctx ∨ dual (instances V p ρ) ∈ c.ctx) ∧
  ∀ x t, p = .ex x t → dual (instances V p ρ) ∈ c.ctx →
    ∃ j, dual (instances V t (Function.update ρ x j)) ∈ c.ctx

theorem Cond.witness (c : Cond R e) {x : Nat} {p : Fml} {ρ : Env}
    (m : dual (instances V (.ex x p) ρ) ∈ c.ctx) :
    ∃ q ≤ c, ∃ j, dual (instances V p (Function.update ρ x j)) ∈ q.ctx := by
  obtain ⟨n,s⟩ := seq_supported c.fin c.supp
  obtain ⟨b,t⟩ := uniform_support (Set.finite_singleton (instances V (.ex x p) ρ))
    (by simpa using instances_supported V (.ex x p) ρ)
  let j := max n b
  let D := dual (instances V p (Function.update ρ x j))
  have bad : ¬ Proves R e (insert D c.ctx) := by
    rintro ⟨h,l,d⟩
    apply c.bad
    refine ⟨_,next_low l,fun σ => ?_⟩
    let F := fun i => (p.expand V (Function.update (σ ∘ ρ) x i)).neg
    have mem : Form.node true (fun _ => True) F ∈ Seq c.ctx σ :=
      ⟨_,m,by simp [dual, instances, Fml.expand, Form.neg, F]⟩
    refine .conj mem (fun _ _ => Order.lt_succ h) ?_
    intro i _
    let τ := Function.update σ j i
    have same : ∀ k, k < j → τ k = σ k :=
      fun _ u => Function.update_of_ne u.ne _ _
    have m' := d τ
    rw [seq_insert, s τ σ (fun k u => same k (u.trans_le (le_max_left n b)))] at m'
    have a : D τ = F i := by
      have ex := t τ σ (fun k u => same k (u.trans_le (le_max_right n b))) _
        (Set.mem_singleton _)
      simp only [instances,Fml.expand,Form.node.injEq,true_and] at ex
      rw [show D τ = _ from congrArg Form.neg (inst_subst V p ρ τ x j)]
      have tj : τ j = i := Function.update_self _ _ _
      rw [tj]
      exact congrArg Form.neg (congrFun ex i)
    rwa [a] at m'
  obtain ⟨q,h,u⟩ := c.add (inst_good V p (Function.update ρ x j)).dual.1 bad
  exact ⟨q,h,j,u⟩

theorem dense (V : Voc) (p : Fml) (ρ : Env) (c : Cond R e) :
    ∃ q ≤ c, settles V p ρ q := by
  obtain ⟨q,h,a|a⟩ := c.decide (inst_good V p ρ)
  · exact ⟨q,h,.inl a,fun _ _ _ u => (q.no_pair (inst_good V p ρ).2 a u).elim⟩
  · by_cases t : ∃ x f, p = Fml.ex x f
    · obtain ⟨x,f,rfl⟩ := t
      obtain ⟨r,b,j,w⟩ := q.witness a
      refine ⟨r,b.trans h,.inr (Cond.contains b a),?_⟩
      intro y g eq _
      cases eq
      exact ⟨j,w⟩
    · exact ⟨q,h,.inr a,fun x f eq => (t ⟨x,f,eq⟩).elim⟩

structure Generic (R : Rel) (e : Ord) (V : Voc) where
  G : Set (Cond R e)
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q
  start : ∃ p ∈ G, (fun σ => Form.lit true (σ 0)) ∈ p.ctx
  full : ∀ p ρ, ∃ q ∈ G, settles V p ρ q

theorem generic (V : Voc) [IsWellOrder Nat R] (l : epsilonAbove e < type R) :
    Nonempty (Generic R e V) := by
  obtain ⟨a,ha⟩ := initial l
  let D := fun (q : Query) (c : Cond R e) => settles V q.1 (vals q) c
  letI : Countable Query := countable_assignments
  obtain ⟨G,s,m,h⟩ := meet_dense a D (fun _ => dense V _ _)
  refine ⟨G,m,⟨a,s,ha⟩,?_⟩
  intro p ρ
  obtain ⟨q,rfl,t⟩ := compress p ρ
  obtain ⟨c,b,k⟩ := h q
  unfold D settles at k
  rw [inst_congr (V := V) t] at k
  refine ⟨c,b,k.1,?_⟩
  intro x f e u
  obtain ⟨j,v⟩ := k.2 _ _ e u
  refine ⟨j,?_⟩
  have same : ∀ i, i < f.bound → Function.update (vals q) x j i =
      Function.update ρ x j i := by
    intro i hi
    by_cases eq : i = x
    · simp [eq]
    rw [Function.update_of_ne eq,Function.update_of_ne eq]
    apply t
    rw [e,Fml.bound]
    exact hi.trans_le (le_max_right _ _)
  rwa [inst_congr (V := V) same] at v

end OneY.PairPTO.ACA
