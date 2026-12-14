import OneYTruth.Gap.LateCompile

/-! For a late stage, code the parameters once and instantiate the
distinguished last slot separately for each possible child. Exact
matching of the parser's payload and the length of the old word
prevents unintended witnesses. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open OneY.PairPTO.ACA.Second Reduct Formula Function NameCode
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)} {i j : Index H k}
    {n m d : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {φ : Formula}
    {σ : ℕ → S.level i} {τ : ℕ → Num V}

theorem prefix_list (stage : S.stage = Prod.fst) (σ : ℕ → S.level i) (r : ℕ) :
    ∃ n g, ∃ τ : ℕ → Num V, ListOf H i n g ∧ ∀ u, u < r →
      cast H (τ u) < cast H n ∧ ∃ s, Read H g (τ u) s ∧ S.name s = (σ u).val := by
  induction r with
  | zero =>
    exact ⟨zNum H,_,fun _ => zNum H,ListOf.nil H i,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨n,g,τ,l,h⟩ := ih
    obtain ⟨s,b,e⟩ := (σ r).property
    rw [stage] at b
    obtain ⟨q,p,w⟩ := l.append (s:=s) b
    refine ⟨bump H n,q,update τ r n,w,?_⟩
    intro j m
    rcases (Nat.lt_succ_iff.mp m).lt_or_eq with k|rfl
    · rw [update_of_ne k.ne]
      obtain ⟨d,t,u,v⟩ := h _ k
      exact ⟨d.trans (bump_gt H n),_,(p.read _ _).mpr (.inl u),v⟩
    rw [update_self]
    exact ⟨bump_gt H n,s,(p.read _ _).mpr (.inr ⟨rfl,rfl⟩),e⟩

theorem late_exact (l : ListOf H i n g) (w : Well (part V) f (pos H (bump H n))) :
    LateChild H i R (pair H f g) s ↔
      s.1 < i ∧ ∃ q, Push H g n s q ∧ Sat H i R (bump H n) f q := by
  constructor
  · rintro ⟨b,m,u,v,p,h,_,r⟩
    obtain ⟨rfl,rfl⟩ := p.injective (pair_spec H f g)
    obtain rfl := l.length h
    exact ⟨b,r⟩
  exact fun ⟨b,r⟩ => ⟨b,n,f,g,pair_spec _ _ _,l,w,r⟩

theorem late_formula (c : Realizes S i R) (stage : S.stage = Prod.fst)
    (m : Matrix false φ) (σ : ℕ → S.level i) :
    ∃ a, ∀ s, LateChild H i R a s ↔
      s.1 < i ∧ ∃ z : S.level i, z.val = S.name s ∧
        NotationAt.holds S i (update σ 0 z) φ := by
  obtain ⟨n,g,τ,l,h⟩ := prefix_list stage σ (width φ)
  let δ := fun u => if u ≠ 0 ∧ u < width φ then τ u else n
  let ρ := fun (x : S.level i) u => if u ≠ 0 ∧ u < width φ then σ u else x
  have bound : FitsSlots H (bump H n) δ := by
    intro u
    unfold δ
    split
    · next b => exact (h _ b.2).1.trans (bump_gt H n)
    exact bump_gt H n
  obtain ⟨f,w,r⟩ := translate c stage m _ _ bound
  have fit (s : Symbol H k) {q} (p : Push H g n s q)
      (x : S.level i) (e : x.val = S.name s) : Matches S i q δ (ρ x) := by
    intro u
    unfold δ ρ
    split
    · next b =>
      obtain ⟨_,v,t,d⟩ := h _ b.2
      exact ⟨v,(p.read _ _).mpr (.inl t),d⟩
    exact ⟨s,(p.read _ _).mpr (.inr ⟨rfl,rfl⟩),e.symm⟩
  have real (x : S.level i) : NotationAt.holds S i (ρ x) φ ↔
      NotationAt.holds S i (update σ 0 x) φ := by
    apply (Ren.identity φ).transfer _ (fun _ _ => rfl)
    intro u q
    by_cases a : u = 0
    · subst u; simp [ρ]
    simp [ρ,a,BoundedDef.free_lt q]
  refine ⟨pair H f g,fun s => ?_⟩
  rw [late_exact l w]
  refine and_congr_right fun b => ?_
  constructor
  · rintro ⟨q,p,z⟩
    let x : S.level i := ⟨S.name s,s,by rw [stage]; exact b,rfl⟩
    exact ⟨x,rfl,(real x).mp ((r q (p.keeps l b) _ (fit s p x rfl)).mp z)⟩
  rintro ⟨x,e,t⟩
  obtain ⟨q,p,v⟩ := l.append (s := s) b
  exact ⟨q,p,(r _ v _ (fit s p x e)).mpr ((real _).mpr t)⟩

theorem late_define (stage : S.stage = Prod.fst)
    (rows : ∀ i, Late H i → ∃ R, Realizes S i R ∧
      ∀ a s, S.child s (i,a) ↔ LateChild H i R a s) : LateDef S := by
  intro i j h d φ m σ
  obtain ⟨R,c,e⟩ := rows i h
  obtain ⟨a,r⟩ := late_formula c stage m σ
  refine ⟨S.name (i,a),⟨_,by rw [stage]; exact d,rfl⟩,fun y => ?_⟩
  rw [S.mem_iff]
  constructor
  · rintro ⟨s,b,rfl⟩
    exact ((r _).mp ((e _ _).mp b)).2
  rintro ⟨z,rfl,p⟩
  obtain ⟨s,l,f⟩ := z.property
  rw [stage] at l
  exact ⟨s,(e _ _).mpr ((r _).mpr ⟨l,z,f.symm,p⟩),f⟩

#print axioms late_define
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
