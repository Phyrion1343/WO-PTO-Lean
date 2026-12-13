import OneYTruth.OmegaPTO.FormulaFair
import OneYTruth.OmegaPTO.FairStagePR
import OneYTruth.OmegaPTO.FormulaPlan

/-! Standard numerical program. Its physical edge predicate is
primitive recursive. In particular this step does not use a decision
procedure for eventual truth of a positive atom. -/
namespace OmegaY.PTO.Sentence.Local
open OneY.PairPTO.ACA Geo Keys
open scoped Fair.Code

noncomputable def stages (K r : Nat) : Plan Nat where
  width t := (Fair.atTime K r t).n
  pos t := (Fair.atTime K r t).pos
  edge t l p x y := (Fair.atTime K r t).A l (numericKey K p) x y

theorem effective (K r : Nat) : (stages K r).Effective := by
  refine ⟨Fair.Code.pr_width K r,Fair.Code.pr_physical K r,?_⟩
  exact Fair.Code.pr_facts K r Primrec.fst (Primrec.fst.comp Primrec.snd)
    ((numericKey_pr K).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

variable {K r x y p q i n c u d : Nat}

theorem natKey (K p : Nat) : key (Equiv.refl Nat) K p = numericKey K p := by
  funext i
  simp only [key,numericKey,Pi.toLex_apply]
  cases entry p i.val <;> rfl

theorem represent (q : Key K Nat) : ∃ p, numericKey K p = q := by
  obtain ⟨p,v⟩ := key_surj (Equiv.refl Nat) q
  exact ⟨p,(natKey K p).symm.trans v⟩

theorem fits_nat : Fits Nat.succ entry K p x ↔ PTO.Fits (numericKey K p) x := by
  have h := Names.fits (K:=K) (r:=0) (E:=fun _ => False)
    (names_order (Equiv.refl Nat)) p x
  rw [natKey] at h
  simp only [Data.Fits,Data.Le,Data.Lt,num_order,order_nat,value_nat,arity_nat,
    orderSet,Nat.unpair_pair,Equiv.refl_apply] at h
  refine Iff.trans ?_ h
  change _ ↔ ∀ i, i < K → (0 = entry p i ∨ ∃ v, v.succ = entry p i ∧ (v = x ∨ v < x)) ∧
    ∀ j, j < i → ¬ Smaller Nat.succ (entry p i) (entry p j)
  simp only [Fits,not_lt,le_iff_eq_or_lt]

theorem earlier_nat : Earlier Nat.succ entry K p q ↔ numericKey K p < numericKey K q := by
  have h := Names.earlier (K:=K) (r:=0) (E:=fun _ => False)
    (names_order (Equiv.refl Nat)) p q
  rw [natKey,natKey] at h
  simp only [Data.Earlier,Data.Lt,num_order,order_nat,value_nat,arity_nat,
    orderSet,Nat.unpair_pair,Equiv.refl_apply] at h
  exact h

theorem below_nat : Below Nat.succ entry K p q ↔ numericKey K p ≤ numericKey K q := by
  rw [Below,earlier_nat,le_iff_lt_or_eq]
  have h := key_eq (K:=K) (r:=0) (L:=fun _ => False) (E:=fun _ => False) (Equiv.refl Nat) p q
  rw [natKey,natKey] at h
  simp only [Data.Equal,num_order,value_nat,arity_nat] at h
  exact or_congr Iff.rfl h

theorem decode_zero (p : Nat) (i : Fin K) :
    numericKey K p i = ⊤ ↔ 0 = entry p i.val := by
  simp only [numericKey,Pi.toLex_apply]
  cases entry p i.val <;> simp [Fair.coord]

theorem decode_succ (p : Nat) (i : Fin K) (x : Nat) :
    numericKey K p i = ↑x ↔ x.succ = entry p i.val := by
  simp only [numericKey,Pi.toLex_apply]
  cases entry p i.val <;> simp [Fair.coord,eq_comm]

theorem from_old (fit : PTO.Fits (numericKey K q) x) (xn : x < n)
    (eq : numericKey K p = mapKey (old c u) (numericKey K q))
    (rev : ∀ j, j < n → Plan.Fixed c u (old c u j) ∧ entry d (old c u j) = j) :
    FromOld Nat.succ entry K c u d p q := by
  intro j jk
  let a : Fin K := ⟨j,jk⟩
  have e := congrFun eq a
  cases h : numericKey K q a with
  | top =>
    refine .inl ⟨(decode_zero p a).mp ?_,(decode_zero q a).mp h⟩
    simp [e,mapKey,h]
  | coe z =>
    obtain ⟨k,b⟩ := rev z ((fit.2 a z h).trans_lt xn)
    refine .inr ⟨old c u z,(decode_succ p a _).mp ?_,k,?_⟩
    · simp [e,mapKey,h]
    · rw [b]
      exact (decode_succ q a z).mp h

end OmegaY.PTO.Sentence.Local
#print axioms OmegaY.PTO.Sentence.Local.effective
