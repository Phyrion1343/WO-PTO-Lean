import OneYTruth.OmegaPTO.FormulaPlan

/-! Genuine finite-key transport over a nonstandard number domain.  In
particular, a code representing a given template need not be unique. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA.Geo

variable {N : Type} [LinearOrder N] [Zero N] (M : Model N)

def Lift (K f p q : N) : Prop :=
  ∀ i, i < K →
    (0 = M.atIndex p i → 0 = M.atIndex q i) ∧
    ∀ x, M.S x = M.atIndex p i → M.S (M.atIndex f x) = M.atIndex q i

theorem inj : Function.Injective M.S := by
  intro a b e
  exact le_antisymm (M.lt_next_iff.mp ((M.lt_next a).trans_eq e))
    (M.lt_next_iff.mp ((M.lt_next b).trans_eq e.symm))

theorem nz (x : N) : M.S x ≠ 0 := (lt_of_le_of_lt (M.zero _) (M.lt_next x)).ne'

theorem split_num (x : N) : 0 = x ∨ ∃ i, M.S i = x := by
  by_contra h
  have no : ∀ y, y ≠ x := M.ind (M.idFn.eq (M.K x)).neg
    (fun e => h (.inl e)) (fun i _ e => h (.inr ⟨i,e⟩))
  exact no x rfl

theorem lift_def (K : N) {f p q : N → N} (df : Fn M f) (dp : Fn M p) (dq : Fn M q) :
    Ad M (fun i => Lift M K (f i) (p i) (q i)) := by
  apply M.all (p := fun z i => i < K →
    (0 = M.atIndex (p z) i → 0 = M.atIndex (q z) i) ∧
    ∀ x, M.S x = M.atIndex (p z) i → M.S (M.atIndex (f z) x) = M.atIndex (q z) i)
  intro z i dz di
  have a := (dp.comp dz).idx di
  have b := (dq.comp dz).idx di
  refine (di.lt (M.K K)).imp ((((M.K 0).eq a).imp ((M.K 0).eq b)).and ?_)
  apply M.all (p := fun y x => M.S x = M.atIndex (p (z y)) (i y) →
    M.S (M.atIndex (f (z y)) x) = M.atIndex (q (z y)) (i y))
  intro y x dy dx
  exact (dx.succ.eq (a.comp dy)).imp ((((df.comp dz).comp dy).idx dx).succ.eq (b.comp dy))

theorem lift_exists (K f p : N) : ∃ q, Lift M K f p q := by
  let r := fun i v => (0 = M.atIndex p i → 0 = v) ∧
    ∀ x, M.S x = M.atIndex p i → M.S (M.atIndex f x) = v
  have a : Bin M r := by
    intro i v di dv
    have b := (M.K p).idx di
    refine (((M.K 0).eq b).imp ((M.K 0).eq dv)).and ?_
    apply M.all (p := fun z x => M.S x = M.atIndex p (i z) → M.S (M.atIndex f x) = v z)
    intro z x dz dx
    exact (dx.succ.eq (b.comp dz)).imp (((M.K f).idx dx).succ.eq (dv.comp dz))
  have tot (i : N) : ∃ v, r i v := by
    rcases split_num M (M.atIndex p i) with h|⟨x,h⟩
    · exact ⟨0,fun _ => rfl,fun j e => (nz M j (e.trans h.symm)).elim⟩
    · exact ⟨_,fun e => (nz M x (h.trans e.symm)).elim,
        fun j e => congrArg (fun y => M.S (M.atIndex f y)) (inj M (e.trans h.symm))⟩
  obtain ⟨g,dg,s⟩ := M.pick a tot
  obtain ⟨q,b⟩ := M.collect dg K
  exact ⟨q,fun i hi => by rw [b i hi]; exact s i⟩

variable {M} {K f g p q v w x y n c u d : N}

theorem Lift.eq (a : Lift M K f p q) (b : Lift M K f v w)
    {i j : N} (ik : i < K) (jk : j < K) (eq : M.atIndex p i = M.atIndex v j) :
    M.atIndex q i = M.atIndex w j := by
  rcases split_num M (M.atIndex p i) with h|⟨z,h⟩
  · exact ((a i ik).1 h).symm.trans ((b j jk).1 (h.trans eq))
  · exact ((a i ik).2 _ h).symm.trans ((b j jk).2 _ (h.trans eq))

theorem coord_bound (h : Fits M.S M.atIndex K p x) {i z : N}
    (ik : i < K) (e : M.S z = M.atIndex p i) : z ≤ x := by
  rcases (h i ik).1 with a | ⟨u,a,b⟩
  · exact (nz M z (e.trans a.symm)).elim
  · exact le_of_eq_of_le (inj M (e.trans a.symm)) (le_of_not_gt b)

theorem Lift.agree (a : Lift M K f p q) (h : Fits M.S M.atIndex K p x)
    (e : ∀ y, y ≤ x → M.atIndex f y = M.atIndex g y) : Lift M K g p q := by
  intro i ik
  refine ⟨(a i ik).1,fun y v => ?_⟩
  rw [← e y (coord_bound h ik v)]
  exact (a i ik).2 y v

theorem Lift.old (a : Lift M K g p q) (h : Fits M.S M.atIndex K p x)
    (k : FromOld M.S M.atIndex K c u d p v)
    (e : ∀ y, y ≤ x → Plan.Fixed c u y → M.atIndex g y = M.atIndex f (M.atIndex d y)) :
    Lift M K f v q := by
  intro i ik
  rcases k i ik with ⟨t,j⟩|⟨z,t,l,j⟩
  · exact ⟨fun _ => (a i ik).1 t,fun y hy => (nz M _ (hy.trans j.symm)).elim⟩
  · refine ⟨fun r => (nz M _ (j.trans r.symm)).elim,fun y hy => ?_⟩
    rw [inj M (hy.trans j.symm),← e z (coord_bound h ik t) l]
    exact (a i ik).2 z t

end OmegaY.PTO.Sentence.Local
#print axioms OmegaY.PTO.Sentence.Local.lift_exists
