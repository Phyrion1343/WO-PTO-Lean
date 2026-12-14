import OneYTruth.Gap.EarlyOut

/-!
# A standard definition with an arbitrary finite list of parameters

Pack just the external formula's finite free-variable bound into an
internal valuation. After substitution every remaining slot is filled
by the candidate member. The initial valuation need not have standard
length, and the truth set must still cover all internal formulas.
-/
namespace OmegaY.PTO.Gap.Thin.Truth
open OneY.PairPTO.ACA.Second Reduct Formula Function Parse
variable {U : Type} {V : ℕ → U → U → Prop} {a b d t : U}

theorem pack_env (H : HeadData V) (r : RowTest V a d t)
    (σ : ℕ → Inside V a) (k : ℕ) :
    ∃ v n, ∃ τ : ℕ → U, Mem V v d ∧ Graph.OnDomain V v n ∧ FiniteOrd V n ∧
      ∀ i, i < k → Mem V (τ i) n ∧ Graph.Entry V v (τ i) (σ i).val := by
  induction k with
  | zero =>
    obtain ⟨v,n,w,l,u⟩ := start r
    exact ⟨v,n,fun _ => n,w,l,u,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨v,n,τ,w,l,_,e⟩ := ih
    obtain ⟨v',n',w',_,l',u,c,j,s⟩ := r.1.push H w l (σ k).property
    refine ⟨v',n',update τ k n,w',l',u,?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h|rfl
    · rw [update_of_ne h.ne]
      exact ⟨(c _).mpr (.inl (e _ h).1),s _ _ (e _ h).2⟩
    rw [update_self]
    exact ⟨(c _).mpr (.inr rfl),j⟩

theorem many_param (H : HeadData V) (r : RowTest V a d t)
    (s : Levels.Def V (tests V) b a d t) {p : Formula} (m : Matrix false p)
    (σ : ℕ → Inside V a) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔ ∃ x : Inside V a, x.val = z ∧
      EdgeCode.Sat (inner V a) p (update σ 0 x) := by
  obtain ⟨v,n,τ,w,l,u,e⟩ := pack_env H r σ (width p)
  obtain ⟨k,c,hk⟩ := finite_succ H u
  let δ := fun i => if i ≠ 0 ∧ i < width p then τ i else n
  let ρ := fun (x : Inside V a) i => if i ≠ 0 ∧ i < width p then σ i else x
  obtain ⟨f,h,t⟩ := represent H r m k hk δ (by
    intro i
    apply (c _).mpr
    unfold δ
    split
    · next h => exact .inl (e _ h.2).1
    exact .inr rfl)
  obtain ⟨g,y,o⟩ := s.2 f v ⟨w,n,k,l,c,h⟩
  have fit (x : Inside V a) {v' : U} (a' : Val.Append V v x.val v') :
      Match V a v' δ (ρ x) := by
    intro i
    apply (a'.entry H l).mpr
    unfold δ ρ
    split
    · next h => exact .inl (e _ h.2).2
    exact .inr ⟨rfl,rfl⟩
  have real (x : Inside V a) : EdgeCode.Sat (inner V a) p (ρ x) ↔
      EdgeCode.Sat (inner V a) p (update σ 0 x) := by
    apply (Ren.identity p).transfer _ (fun _ _ => rfl)
    intro i q
    by_cases h : i = 0
    · subst i; simp [ρ]
    simp [ρ,h,BoundedDef.free_lt q]
  refine ⟨g,y,fun z => ?_⟩
  rw [o z]
  constructor
  · rintro ⟨j,v',m',a',hit⟩
    exact ⟨⟨z,j⟩,rfl,(real _).mp ((t v' m' (push_length H r m' l c a') _
      (fit ⟨z,j⟩ a')).mp hit)⟩
  rintro ⟨x,rfl,q⟩
  obtain ⟨v',m',a'⟩ := r.1.2.2 _ w _ x.property
  exact ⟨x.property,v',m',a',(t v' m' (push_length H r m' l c a') _
    (fit x a')).mpr ((real _).mpr q)⟩

#print axioms many_param
end OmegaY.PTO.Gap.Thin.Truth
