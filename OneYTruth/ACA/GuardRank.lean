import OneYTruth.PairPTO.Presentation
import OneYTruth.ACA.GuardKB

/-! Any ordering containing coherent codes for all finite descending
chains of a presentation dominates its order type. Digits need not
separate different chains, and the code of a node need not be unique.
The only comparison used is strict descent by proper extension. -/
namespace OneY.PairPTO.ACA.Geo.GuardKB
open Calibration Ordinal

variable (A : Presentation) (valid : Nat → Prop) (len : Nat → Nat)
  (digit : Nat → Nat → Nat)

def Contains : Prop :=
  ∃ f : Nat → Nat → Nat, ∀ k (t : Nat → Nat),
    (∀ i, i+1 < k → A.lt (t (i+1)) (t i)) →
    ∃ x, valid x ∧ len x = k ∧ ∀ i, i < k → digit x i = f i (t i)

theorem type_lower [IsWellOrder Nat (Lt valid len digit)] (chains : Contains A valid len digit) :
    A.otp ≤ type (Lt valid len digit) := by
  letI := A.wo
  let R := Lt valid len digit
  obtain ⟨f,all⟩ := chains
  have rank (a : Nat) : ∀ (k : Nat) (t : Nat → Nat) (x : Nat), t k = a →
      (∀ i, i+1 < k+1 → A.lt (t (i+1)) (t i)) →
      valid x → len x = k+1 → (∀ i, i < k+1 → digit x i = f i (t i)) →
      typein A.lt a ≤ typein R x := by
    induction a using A.wo.wf.induction with
    | h a ih =>
      intro k t x e dec vx lx dx
      apply le_of_forall_lt
      intro o ho
      obtain ⟨b,rfl⟩ := typein_surj A.lt (ho.trans (typein_lt_type _ _))
      have ba := (typein_lt_typein A.lt).mp ho
      let s := fun i => if i < k+1 then t i else b
      have d : ∀ i, i+1 < k+2 → A.lt (s (i+1)) (s i) := by
        intro i hi
        by_cases h : i < k
        · simpa [s,h,show i < k+1 by omega] using dec i (by omega)
        · obtain rfl : i = k := by omega
          simpa [s,e] using ba
      obtain ⟨y,vy,ly,dy⟩ := all (k+2) s d
      have desc : R y x := by
        refine .inr ⟨vy,vx,.inr ⟨?_,.inl (by omega)⟩⟩
        intro i hi
        rw [dy i (by omega),dx i (by omega)]
        simp [s,show i < k+1 by omega]
      exact lt_of_le_of_lt (ih b ba (k+1) s y (by simp [s]) d vy ly dy)
        ((typein_lt_typein R).mpr desc)
  apply le_of_forall_lt
  intro o ho
  obtain ⟨a,rfl⟩ := typein_surj A.lt ho
  obtain ⟨x,vx,lx,dx⟩ := all 1 (fun _ => a) (by intro i hi; omega)
  exact lt_of_le_of_lt (rank a 0 (fun _ => a) x rfl (by intro i hi; omega) vx lx dx)
    (typein_lt_type _ _)

private theorem ir (x : Nat) : ¬ Lt valid len digit x x := by
  rintro (⟨i,v|l⟩|⟨_,_,⟨k,_,_,_,l⟩|⟨_,l|⟨_,l⟩⟩⟩)
  · exact i v
  all_goals exact lt_irrefl _ l

private theorem step (x y z : Nat) :
    Lt valid len digit x y → Lt valid len digit y z → Lt valid len digit x z := by
  rintro (⟨bad,a⟩|⟨vx,vy,a⟩) (⟨wrong,b⟩|⟨vy',vz,b⟩)
  · exact .inl ⟨bad,b.imp_right (lt_trans (a.resolve_left wrong))⟩
  · exact .inl ⟨bad,.inl vz⟩
  · exact (wrong vy).elim
  refine .inr ⟨vx,vz,?_⟩
  rcases a with ⟨k,kx,ky,pre,l⟩ | ⟨pre,last⟩ <;>
    rcases b with ⟨m,my,mz,eq,t⟩ | ⟨eq,fin⟩
  · left
    rcases lt_trichotomy k m with km|rfl|mk
    · exact ⟨k,kx,lt_trans km mz,fun i hi =>
        (pre i hi).trans (eq i (lt_trans hi km)),l.trans_eq (eq k km)⟩
    · exact ⟨k,kx,mz,fun i hi => (pre i hi).trans (eq i hi),lt_trans l t⟩
    · exact ⟨m,lt_trans mk kx,mz,fun i hi =>
        (pre i (lt_trans hi mk)).trans (eq i hi),(pre m mk).trans_lt t⟩
  · by_cases kz : k < len z
    · exact .inl ⟨k,kx,kz,fun i hi =>
        (pre i hi).trans (eq i (lt_trans hi kz)),l.trans_eq (eq k kz)⟩
    · exact .inr ⟨fun i hi => (pre i (by omega)).trans (eq i hi),.inl (by omega)⟩
  · exact .inl ⟨m,by omega,mz,fun i hi =>
      (pre i (lt_trans hi my)).trans (eq i hi),(pre m my).trans_lt t⟩
  · exact .inr ⟨fun i hi => (pre i (by omega)).trans (eq i hi),by omega⟩

private theorem compare (x y : Nat)
    (a : ¬ Lt valid len digit x y) (b : ¬ Lt valid len digit y x) : x = y := by
  by_cases vx : valid x
  · by_cases vy : valid y
    · have pre (i : Nat) : i < len x → i < len y → digit x i = digit y i := by
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro ix iy
          rcases lt_trichotomy (digit x i) (digit y i) with l|e|g
          · exact (a (.inr ⟨vx,vy,.inl ⟨i,ix,iy,
              fun j h => ih j h (lt_trans h ix) (lt_trans h iy),l⟩⟩)).elim
          · exact e
          · exact (b (.inr ⟨vy,vx,.inl ⟨i,iy,ix,
              fun j h => (ih j h (lt_trans h ix) (lt_trans h iy)).symm,g⟩⟩)).elim
      by_contra h
      by_cases e : len y < len x ∨ len x = len y ∧ x < y
      · exact a (.inr ⟨vx,vy,.inr ⟨fun i hi => pre i (by omega) hi,e⟩⟩)
      · exact b (.inr ⟨vy,vx,.inr ⟨fun i hi => (pre i hi (by omega)).symm,by omega⟩⟩)
    · exact (b (.inl ⟨vy,.inl vx⟩)).elim
  · by_cases vy : valid y
    · exact (a (.inl ⟨vx,.inl vy⟩)).elim
    exact le_antisymm (le_of_not_gt (fun l => b (.inl ⟨vy,.inr l⟩)))
      (le_of_not_gt (fun l => a (.inl ⟨vx,.inr l⟩)))

theorem strict : IsStrictTotalOrder Nat (Lt valid len digit) where
  irrefl := ir valid len digit
  trans := step valid len digit
  trichotomous := compare valid len digit

end OneY.PairPTO.ACA.Geo.GuardKB
#print axioms OneY.PairPTO.ACA.Geo.GuardKB.type_lower
#print axioms OneY.PairPTO.ACA.Geo.GuardKB.strict
