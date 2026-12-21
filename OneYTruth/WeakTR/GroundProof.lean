import OneYTruth.WeakTR.Clauses

/-! A finite two-sorted tableau with no cuts. Fixed names replace the eigenvariable rule. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

/-- There is no rule to choose an arbitrary class, no class quantification
in the hypotheses, and the name for a failed universal is fixed in advance. -/
inductive Proof : Sheet → Prop where
  | close {Γ} : ¬ConsistentAtoms Γ → Proof Γ
  | use {Γ σ p} : Clause σ p → Proof (⟨true,σ,p⟩ :: Γ) → Proof Γ
  | arrow {Γ σ p q} : ⟨true,σ,.imp p q⟩ ∈ Γ →
      Proof (⟨false,σ,p⟩ :: Γ) → Proof (⟨true,σ,q⟩ :: Γ) → Proof Γ
  | deny {Γ σ p q} : ⟨false,σ,.imp p q⟩ ∈ Γ →
      Proof (⟨true,σ,p⟩ :: ⟨false,σ,q⟩ :: Γ) → Proof Γ
  | inst {Γ σ s x p} (y : ℕ) : ⟨true,σ,.all s x p⟩ ∈ Γ →
      Proof (⟨true,Env.put σ s x y,p⟩ :: Γ) → Proof Γ
  | counter {Γ σ s x p} : ⟨false,σ,.all s x p⟩ ∈ Γ →
      Proof (⟨false,seatPick σ s x p,p⟩ :: Γ) → Proof Γ

structure State where
  ctx : Sheet
  ok : ¬Proof ctx

instance : Preorder State where
  le d c := c.ctx ⊆ d.ctx
  le_refl _ := List.Subset.refl _
  le_trans _ _ _ a b := List.Subset.trans b a

theorem extend {c : State} {d : Line} (h : ¬Proof (d :: c.ctx)) : ∃ e ≤ c, d ∈ e.ctx :=
  ⟨⟨_,h⟩,List.subset_cons_of_subset _ (List.Subset.refl _),List.mem_cons_self⟩

/-- Each pending formula has countably many tasks, one per
specialization for positive universals. -/
inductive Task where
  | collect (σ : Env) (p : Form)
  | expand (c : Line) (y : ℕ)
  deriving Countable

def done (Γ : Sheet) (y : ℕ) : Line → Prop
  | ⟨_,_,.atom _⟩ => True
  | ⟨true,σ,.imp p q⟩ => ⟨false,σ,p⟩ ∈ Γ ∨ ⟨true,σ,q⟩ ∈ Γ
  | ⟨false,σ,.imp p q⟩ => ⟨true,σ,p⟩ ∈ Γ ∧ ⟨false,σ,q⟩ ∈ Γ
  | ⟨true,σ,.all s x p⟩ => ⟨true,Env.put σ s x y,p⟩ ∈ Γ
  | ⟨false,σ,.all s x p⟩ => ⟨false,seatPick σ s x p,p⟩ ∈ Γ

def meets : Task → State → Prop
  | .collect σ p, c => Clause σ p → ⟨true,σ,p⟩ ∈ c.ctx
  | .expand t y, c => (∀ d ≤ c, t ∉ d.ctx) ∨ done c.ctx y t

theorem work (d : State) (t : Line) (y : ℕ) (i : t ∈ d.ctx) :
    ∃ e ≤ d, done e.ctx y t := by
  match t with
  | ⟨_,_,.atom _⟩ => exact ⟨d,le_rfl,trivial⟩
  | ⟨true,σ,.imp p q⟩ =>
    by_cases a : Proof (⟨false,σ,p⟩ :: d.ctx)
    · obtain ⟨e,k,j⟩ := extend (c:=d) (d:=⟨true,σ,q⟩) (fun z => d.ok (.arrow i a z))
      exact ⟨e,k,.inr j⟩
    obtain ⟨e,k,j⟩ := extend a
    exact ⟨e,k,.inl j⟩
  | ⟨false,σ,.imp p q⟩ =>
    let e : State := ⟨_,fun z => d.ok (.deny i z)⟩
    have k : e ≤ d := fun _ j => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ j)
    exact ⟨e,k,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩
  | ⟨true,σ,.all s x p⟩ =>
    exact extend (c:=d) (d:=⟨true,Env.put σ s x y,p⟩) (fun z => d.ok (.inst y i z))
  | ⟨false,σ,.all s x p⟩ =>
    exact extend (c:=d) (d:=⟨false,seatPick σ s x p,p⟩) (fun z => d.ok (.counter i z))

theorem dense (t : Task) (c : State) : ∃ d ≤ c, meets t d := by
  match t with
  | .collect σ p =>
    by_cases h : Clause σ p
    · obtain ⟨d,l,i⟩ := extend (c:=c) (d:=⟨true,σ,p⟩) (fun z => c.ok (.use h z))
      exact ⟨d,l,fun _ => i⟩
    exact ⟨c,le_rfl,fun e => (h e).elim⟩
  | .expand t y =>
    by_cases a : ∃ d ≤ c, t ∈ d.ctx
    · obtain ⟨d,l,i⟩ := a
      obtain ⟨e,k,j⟩ := work d t y i
      exact ⟨e,k.trans l,.inr j⟩
    exact ⟨c,le_rfl,.inl (fun d l i => a ⟨d,l,i⟩)⟩

structure Branch where
  states : Set State
  common : ∀ c ∈ states, ∀ d ∈ states, ∃ e ∈ states, e ≤ c ∧ e ≤ d
  full : ∀ t, ∃ c ∈ states, meets t c

theorem start (c : State) : ∃ M : Branch, c ∈ M.states := by
  obtain ⟨G,h,d,f⟩ := ACA.meet_dense c meets dense
  exact ⟨⟨G,d,f⟩,h⟩

#print axioms start

end Book

end OneY.WeakTR.Source
