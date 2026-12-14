import OneYTruth.Gap.AuxSupport

/-! From a context without finite refutation to a directed family
of contexts deciding every formula instance and supplying witnesses. -/
namespace OmegaY.PTO.Gap.Aux
open OneY.PairPTO.ACA
variable {K r m : ℕ} {T : Theory K r m}
  {p q : F K r m} {σ : Env} {s : Kind} {x : ℕ}

structure Cond (T : Theory K r m) where
  ctx : Context K r m
  ok : ¬Refute T ctx

namespace Cond
instance : Preorder (Cond T) where
  le d c := c.ctx ⊆ d.ctx
  le_refl _ := List.Subset.refl _
  le_trans _ _ _ a b := List.Subset.trans b a

theorem extend {c : Cond T} {d : Claim K r m} (h : ¬ Refute T (d :: c.ctx)) :
    ∃ e ≤ c, d ∈ e.ctx :=
  ⟨⟨_,h⟩,List.subset_cons_of_subset _ (List.Subset.refl _),List.mem_cons_self⟩

theorem decide (c : Cond T) (σ : Env) (p : F K r m) :
    ∃ d ≤ c, ∃ b, (⟨b,σ,p⟩ : Claim K r m) ∈ d.ctx := by
  by_cases a : Refute T (⟨true,σ,p⟩ :: c.ctx)
  · obtain ⟨d,l,m⟩ := extend (c:=c) (d:=⟨false,σ,p⟩) (fun b => c.ok (.cut σ p a b))
    exact ⟨d,l,false,m⟩
  obtain ⟨d,l,m⟩ := extend a
  exact ⟨d,l,true,m⟩

inductive Task (K r m : ℕ) where
  | choose (σ : Env) (p : F K r m)
  | axiomAt (σ : Env) (p : F K r m)
  | arrow (b : Bool) (σ : Env) (p q : F K r m)
  | all (b : Bool) (σ : Env) (s : Kind) (x y : ℕ) (p : F K r m)
  deriving Countable

def settled : Task K r m → Cond T → Prop
  | .choose σ p, d => ∃ b, (⟨b,σ,p⟩ : Claim K r m) ∈ d.ctx
  | .axiomAt σ p, d => p ∈ T → ⟨true,σ,p⟩ ∈ d.ctx
  | .arrow true σ p q, d => ⟨false,σ,.imp p q⟩ ∈ d.ctx ∨
      ⟨false,σ,p⟩ ∈ d.ctx ∨ ⟨true,σ,q⟩ ∈ d.ctx
  | .arrow false σ p q, d => ⟨true,σ,.imp p q⟩ ∈ d.ctx ∨
      ⟨true,σ,p⟩ ∈ d.ctx ∧ ⟨false,σ,q⟩ ∈ d.ctx
  | .all true σ s x y p, d => ⟨false,σ,.all s x p⟩ ∈ d.ctx ∨
      ⟨true,Env.put σ s x y,p⟩ ∈ d.ctx
  | .all false σ s x _ p, d => ⟨true,σ,.all s x p⟩ ∈ d.ctx ∨
      ∃ y, (⟨false,Env.put σ s x y,p⟩ : Claim K r m) ∈ d.ctx

theorem dense (t : Task K r m) (c : Cond T) : ∃ d ≤ c, settled t d := by
  match t with
  | .choose σ p => exact decide c σ p
  | .axiomAt σ p =>
    by_cases h : p ∈ T
    · obtain ⟨d,l,i⟩ := extend (c:=c) (d:=⟨true,σ,p⟩) (fun z => c.ok (.use σ h z))
      exact ⟨d,l,fun _ => i⟩
    exact ⟨c,le_rfl,fun e => (h e).elim⟩
  | .arrow true σ p q =>
    obtain ⟨d,l,b,i⟩ := decide c σ (.imp p q)
    cases b with
    | false => exact ⟨d,l,.inl i⟩
    | true =>
      by_cases a : Refute T (⟨false,σ,p⟩ :: d.ctx)
      · obtain ⟨e,k,j⟩ := extend (c:=d) (d:=⟨true,σ,q⟩) (fun z => d.ok (.arrow i a z))
        exact ⟨e,k.trans l,.inr (.inr j)⟩
      obtain ⟨e,k,j⟩ := extend a
      exact ⟨e,k.trans l,.inr (.inl j)⟩
  | .arrow false σ p q =>
    obtain ⟨d,l,b,i⟩ := decide c σ (.imp p q)
    cases b with
    | true => exact ⟨d,l,.inl i⟩
    | false =>
      let e : Cond T := ⟨_,fun z => d.ok (.deny i z)⟩
      have k : e ≤ d := fun _ j => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ j)
      exact ⟨e,k.trans l,.inr ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  | .all true σ s x y p =>
    obtain ⟨d,l,b,i⟩ := decide c σ (.all s x p)
    cases b with
    | false => exact ⟨d,l,.inl i⟩
    | true =>
      obtain ⟨e,k,j⟩ := extend (c:=d) (d:=⟨true,Env.put σ s x y,p⟩)
        (fun z => d.ok (.inst y i z))
      exact ⟨e,k.trans l,.inr j⟩
  | .all false σ s x _ p =>
    obtain ⟨d,l,b,i⟩ := decide c σ (.all s x p)
    cases b with
    | true => exact ⟨d,l,.inl i⟩
    | false =>
      obtain ⟨y,h⟩ := fresh s d.ctx
      obtain ⟨e,k,j⟩ := extend (c:=d) (d:=⟨false,Env.put σ s x y,p⟩)
        (fun z => d.ok (.witness y i h z))
      exact ⟨e,k.trans l,.inr ⟨y,j⟩⟩
end Cond

structure Filter (T : Theory K r m) where
  G : Set (Cond T)
  non : G.Nonempty
  directed : ∀ c ∈ G, ∀ d ∈ G, ∃ e ∈ G, e ≤ c ∧ e ≤ d
  full : ∀ t, ∃ d ∈ G, Cond.settled t d

namespace Filter
variable (M : Filter T)
def Has (d : Bool) (σ : Env) (p : F K r m) := ∃ c ∈ M.G, (⟨d,σ,p⟩ : Claim K r m) ∈ c.ctx

theorem start (c : Cond T) : ∃ D : Filter T, c ∈ D.G := by
  obtain ⟨G,h,d,f⟩ := meet_dense c Cond.settled Cond.dense
  exact ⟨⟨G,⟨c,h⟩,d,f⟩,h⟩

theorem decide (σ : Env) (p : F K r m) : ∃ b, M.Has b σ p := by
  obtain ⟨c,g,b,h⟩ := M.full (.choose σ p)
  exact ⟨b,c,g,h⟩

theorem axioms (σ : Env) (h : p ∈ T) : M.Has true σ p := by
  obtain ⟨c,g,u⟩ := M.full (.axiomAt σ p)
  exact ⟨c,g,u h⟩

theorem together (L : Finset (Claim K r m)) (h : ∀ c ∈ L, M.Has c.sign c.env c.form) :
    ∃ d ∈ M.G, ∀ c ∈ L, c ∈ d.ctx := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    obtain ⟨c,g⟩ := M.non
    exact ⟨c,g,by simp⟩
  | @insert a L _ ih =>
    obtain ⟨d,g,i⟩ := ih (fun c m => h c (Finset.mem_insert_of_mem m))
    obtain ⟨e,u,j⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨f,v,l,r⟩ := M.directed d g e u
    refine ⟨f,v,fun c m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl | m
    · exact (show e.ctx ⊆ f.ctx from r) j
    · exact (show d.ctx ⊆ f.ctx from l) (i _ m)

end Filter
#print axioms Cond.dense
#print axioms Filter.start
end OmegaY.PTO.Gap.Aux
