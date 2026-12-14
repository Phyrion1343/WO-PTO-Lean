import OneYTruth.Gap.GOneCalcSentence
import OneYTruth.Gap.Lower

/-!
# A strict witness

Take the ordered sum of the uniformly primitive recursive pair
presentations. Code its points by positive numbers and add the point 0
above them all. The rank of 0 dominates every individual block, hence
also the 1-Y order type. No upper bound on the order sum is needed.
-/
namespace OmegaY.PTO.Gap.GOneSum
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal

def pt (r x : ℕ) := (Nat.pair r x).succ

def within (u y : ℕ) := (Calibration.pair u.unpair.1).lt u.unpair.2 y

def cmp (x y : ℕ) :=
  0 < x ∧ (y = 0 ∨ (x-1).unpair.1 < (y-1).unpair.1 ∨
    (x-1).unpair.1 = (y-1).unpair.1 ∧ within (x-1) (y-1).unpair.2)

theorem block (r s x y : ℕ) : cmp (pt r x) (pt s y) ↔
    r < s ∨ r = s ∧ (Calibration.pair r).lt x y := by
  simp [cmp,pt,within]

theorem final_point (r x : ℕ) : cmp (pt r x) 0 := ⟨Nat.succ_pos _,.inl rfl⟩

theorem partition (x : ℕ) : x = 0 ∨ ∃ r y, x = pt r y := by
  cases x with
  | zero => exact .inl rfl
  | succ x => exact .inr ⟨x.unpair.1,x.unpair.2,by simp [pt]⟩

theorem induction (P : ℕ → Prop) (step : ∀ x, (∀ y, cmp y x → P y) → P x) : ∀ x, P x := by
  have parts (r : ℕ) : ∀ x, P (pt r x) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x
      induction x using (Calibration.pair r).wo.wf.induction with
      | h x prev =>
        apply step
        intro y h
        rcases partition y with rfl|⟨s,z,rfl⟩
        · exact (Nat.lt_irrefl _ h.1).elim
        rcases (block _ _ _ _).mp h with l|⟨rfl,e⟩
        · exact ih _ l z
        exact prev _ e
  intro x
  rcases partition x with rfl|⟨r,y,rfl⟩
  · apply step
    intro y h
    rcases partition y with rfl|⟨r,z,rfl⟩
    · exact (Nat.lt_irrefl _ h.1).elim
    exact parts r z
  exact parts r y

instance ordered : IsWellOrder ℕ cmp where
  wf := ⟨induction (Acc cmp) (fun x h => Acc.intro x h)⟩
  trichotomous x y p q := by
    rcases partition x with rfl|⟨r,x,rfl⟩ <;> rcases partition y with rfl|⟨s,y,rfl⟩
    · rfl
    · exact (q (final_point _ _)).elim
    · exact (p (final_point _ _)).elim
    have e := Nat.le_antisymm
      (Nat.le_of_not_gt fun h => q ((block _ _ _ _).mpr (.inl h)))
      (Nat.le_of_not_gt fun h => p ((block _ _ _ _).mpr (.inl h)))
    subst s
    haveI := (Calibration.pair r).wo
    exact congrArg (pt r) (Std.Trichotomous.trichotomous (r:=(Calibration.pair r).lt) x y
      (fun h => p ((block _ _ _ _).mpr (.inr ⟨rfl,h⟩)))
      (fun h => q ((block _ _ _ _).mpr (.inr ⟨rfl,h⟩))))

theorem within_pr : PrimrecRel within := by
  have a := Primrec.unpair.comp (Primrec.fst : Primrec (fun z : ℕ × ℕ => z.1))
  exact Sparse.Code.uniform_lt.comp ((Primrec.fst.comp a).pair
    ((Primrec.snd.comp a).pair Primrec.snd))

theorem cmp_pr : PrimrecRel cmp := by
  have t : Primrec (fun z : ℕ × ℕ => z.1) := Primrec.fst
  have u : Primrec (fun z : ℕ × ℕ => z.2) := Primrec.snd
  have i := Primrec.nat_sub.comp t (Primrec.const 1)
  have j := Primrec.unpair.comp (Primrec.nat_sub.comp u (Primrec.const 1))
  have a := Primrec.fst.comp (Primrec.unpair.comp i)
  have b := Primrec.fst.comp j
  exact (Primrec.nat_lt.comp (Primrec.const 0) t).and
    ((Primrec.eq.comp u (Primrec.const 0)).or ((Primrec.nat_lt.comp a b).or
      ((Primrec.eq.comp a b).and (within_pr.comp i (Primrec.snd.comp j)))))

theorem lower : alpha < type cmp := by
  apply lt_of_le_of_lt _ (typein_lt_type cmp 0)
  apply pair_cofinal.2
  rintro _ ⟨r,rfl⟩
  let A := Calibration.pair r
  letI := A.wo
  have ranks (x : ℕ) : typein A.lt x ≤ typein cmp (pt r x) := by
    induction x using A.wo.wf.induction with
    | h x ih =>
      apply le_of_forall_lt
      intro a l
      obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
      have e := (typein_lt_typein _).mp l
      exact (ih y e).trans_lt ((typein_lt_typein _).mpr
        ((block _ _ _ _).mpr (.inr ⟨rfl,e⟩)))
  change type A.lt ≤ _
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := typein_surj A.lt l
  exact (ranks x).trans_lt ((typein_lt_typein _).mpr (final_point _ _))

theorem presentation : ∃ P : Presentation, NoSearch P.index ∧ P.lt = cmp := by
  classical
  have d : PrimrecPred (fun z : ℕ => cmp z.unpair.1 z.unpair.2) :=
    PrimrecPred.comp cmp_pr Primrec.unpair
  obtain ⟨c,h,f⟩ := compile_test d
  have e (x y : ℕ) : c.eval (Nat.pair x y) = Part.some (if cmp x y then 1 else 0) := by
    simp [f]
  exact ⟨⟨c,cmp,e,ordered⟩,h,rfl⟩

#print axioms lower
#print axioms presentation
end OmegaY.PTO.Gap.GOneSum
