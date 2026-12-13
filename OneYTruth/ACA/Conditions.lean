import OneYTruth.ACA.Reduction
import OneYTruth.ACA.Support
import OneYTruth.ACA.Henkin
import OneYTruth.ACA.ReadOff

/-! Consistency here excludes only uniform, bounded proofs. A fresh
number name can stand for every numeral when a witness is requested.
The interpretations of names need not be standard in the resulting model. -/
namespace OneY.PairPTO.ACA
open Ordinal
open scoped Ordinal

abbrev Rel := Nat → Nat → Prop
abbrev Voc := Nat → Rel
abbrev Ord := Ordinal.{0}

theorem finite_low (e : Ord) (n : Nat) : (n : Ord) < epsilonAbove e := by
  have pos : 0 < epsilonAbove e := lt_of_le_of_lt bot_le (epsilonAbove_lt e)
  rw [← epsilonAbove_fixed e]
  exact (natCast_lt_omega0 _).trans_le (left_le_opow ω pos)

theorem next_low {e h : Ord} (l : h < epsilonAbove e) :
    Order.succ h < epsilonAbove e := by
  rw [Order.succ_eq_add_one, ← epsilonAbove_fixed e]
  exact isPrincipal_add_omega0_opow _ (by rwa [epsilonAbove_fixed])
    (by rw [epsilonAbove_fixed]; simpa using finite_low e 1)

def dual (A : Family) : Family := fun σ => (A σ).neg
@[simp] theorem dual_dual (A : Family) : dual (dual A) = A :=
  funext fun _ => Form.neg_neg _

def Bdd (A : Family) := ∃ n, ∀ σ, Small n (A σ)
def Good (A : Family) := Supported A ∧ Bdd A

theorem Good.dual {A} (h : Good A) : Good (ACA.dual A) := by
  obtain ⟨⟨n,s⟩,k,b⟩ := h
  exact ⟨⟨n,fun ρ σ l => congrArg Form.neg (s ρ σ l)⟩,k,fun σ => (b σ).neg⟩

theorem inst_good (V : Voc) (p : Fml) (ρ : Env) : Good (instances V p ρ) :=
  ⟨instances_supported _ _ _, p.size, fun σ => p.small V (σ ∘ ρ)⟩

def Proves (R : Rel) (e : Ord) (Γ : Set Family) :=
  ∃ h < epsilonAbove e, ∀ σ, Der R 0 h (Seq Γ σ)

@[simp] theorem seq_insert (A : Family) (Γ : Set Family) (σ : Env) :
    Seq (insert A Γ) σ = insert (A σ) (Seq Γ σ) := Set.image_insert_eq

variable {R : Rel} {e : Ord} {Γ Δ : Set Family} {A B : Family}

theorem Proves.cut (sm : Bdd A) (l : Proves R e (insert A Γ))
    (r : Proves R e (insert (dual A) Γ)) : Proves R e Γ := by
  obtain ⟨k,s⟩ := sm
  obtain ⟨a,ha,la⟩ := l
  obtain ⟨b,hb,lb⟩ := r
  let h := Order.succ (max a b)
  have d (σ : Env) : Der R k h (Seq Γ σ) := by
    have p := la σ
    have q := lb σ
    rw [seq_insert] at p q
    exact .cut (s σ) (Order.lt_succ_iff.mpr (le_max_left _ _))
      (Order.lt_succ_iff.mpr (le_max_right _ _))
      (p.promote (Nat.zero_le _)) (q.promote (Nat.zero_le _))
  -- Lower all instances to the same height before taking any suprema.
  have lower {m : Nat} {t : Ord} (low : t < epsilonAbove e)
      (der : ∀ σ, Der R m t (Seq Γ σ)) : Proves R e Γ := by
    induction m generalizing t with
    | zero => exact ⟨_,low,der⟩
    | succ m ih =>
      exact ih (((isNormal_opow one_lt_omega0).strictMono low).trans_eq (epsilonAbove_fixed _))
        fun σ => (der σ).lower
  exact lower (next_low (max_lt ha hb)) d

structure Cond (R : Rel) (e : Ord) where
  ctx : Set Family
  fin : ctx.Finite
  supp : ∀ A ∈ ctx, Supported A
  bad : ¬ Proves R e ctx

namespace Cond
instance : Preorder (Cond R e) where
  le p q := q.ctx ⊆ p.ctx
  le_refl _ := Set.Subset.refl _
  le_trans _ _ _ a b := b.trans a

theorem contains {p q : Cond R e} (l : p ≤ q) (m : A ∈ q.ctx) : A ∈ p.ctx :=
  (show q.ctx ⊆ p.ctx from l) m

theorem add (p : Cond R e) (s : Supported A) (bad : ¬Proves R e (insert A p.ctx)) :
    ∃ q ≤ p, A ∈ q.ctx := by
  have supp : ∀ B ∈ insert A p.ctx, Supported B := Set.forall_mem_insert.mpr ⟨s,p.supp⟩
  exact ⟨⟨_,p.fin.insert A,supp,bad⟩,Set.subset_insert _ _,Set.mem_insert _ _⟩

theorem decide (p : Cond R e) (g : Good A) :
    ∃ q ≤ p, A ∈ q.ctx ∨ dual A ∈ q.ctx := by
  by_cases l : Proves R e (insert A p.ctx)
  · obtain ⟨q,t,u⟩ := p.add g.dual.1 (fun r => p.bad (Proves.cut g.2 l r))
    exact ⟨q,t,.inr u⟩
  · obtain ⟨q,t,u⟩ := p.add g.1 l
    exact ⟨q,t,.inl u⟩

theorem no_pair (p : Cond R e) (b : Bdd A) (a : A ∈ p.ctx) (d : dual A ∈ p.ctx) : False := by
  obtain ⟨k,s⟩ := b
  apply p.bad
  have low := finite_low e (k*3)
  rw [Ordinal.natCast_mul, Nat.cast_ofNat] at low
  refine ⟨_,low,fun σ => (identity R (s σ)).weaken ?_⟩
  exact Set.insert_subset ⟨_,a,rfl⟩ (Set.singleton_subset_iff.mpr ⟨_,d,rfl⟩)

end Cond

theorem initial [IsWellOrder Nat R] (l : epsilonAbove e < type R) :
    ∃ p : Cond R e, (fun σ => Form.lit true (σ 0)) ∈ p.ctx := by
  let A : Family := fun σ => .lit true (σ 0)
  have s : Supported A := ⟨1,fun _ _ h => congrArg (Form.lit true) (h 0 (by decide))⟩
  have bad : ¬ Proves R e {A} := by
    rintro ⟨h,t,d⟩
    apply l.not_ge
    apply type_le_of_bounded
    intro i
    refine ⟨h,t,?_⟩
    simpa [Seq,A] using d (fun _ => i)
  exact ⟨⟨{A},Set.finite_singleton _,by simpa using s,bad⟩,Set.mem_singleton _⟩

end OneY.PairPTO.ACA
