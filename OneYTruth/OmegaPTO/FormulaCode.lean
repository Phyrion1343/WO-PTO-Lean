import OneYTruth.OmegaPTO.FormulaRaw
import OneYTruth.OmegaPTO.Bands

/-! Standard readback of fixed-arity codes. Codes with the same first
K entries need not be equal as natural numbers. Equality is taken on
the decoded keys, including in the weak-closure clause. -/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO.ACA Keys

def entry (f i : Nat) := Raw.standardModel.lookup (Nat.pair f i)

theorem entry_surj (n : Nat) (v : Fin n → Nat) :
    ∃ f : Nat, ∀ i : Fin n, entry f i.val = v i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,s⟩ := ih (fun i => v i.castSucc)
    have a := Raw.standardModel.append f n (v (Fin.last n))
    rw [standard_less] at a
    obtain ⟨g,last,keep⟩ := a
    refine ⟨g,?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => exact last
    | cast i => exact (keep _ i.isLt).trans (s i)

abbrev std (K r : Nat) (L E : Nat → Prop) := data Raw.standardModel K r L E

variable {X : Type} {K r n : Nat} {L E : Nat → Prop}

theorem value_nat : (std K r L E).val = entry := rfl

theorem order_nat : language standard K r L E 0 = fun x y => L (Nat.pair x y) :=
  funext fun x => funext fun y => propext (decode_eq Raw.standardModel L x y)

theorem num_order : language standard K r L E 2 = (fun x y => x < y) := standard_less

theorem relation_nat (k q x y : Nat) : (std K r L E).R k q x y ↔
    E (Nat.pair (Nat.pair k q) (Nat.pair x y)) :=
  decode_eq Raw.standardModel E _ _

theorem num_nat (a : Nat) : num Raw.standardModel a = a := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih

theorem arity_nat : (std K r L E).arity = K := num_nat _
theorem layers_nat : (std K r L E).layers = r := num_nat _

def coord (e : Nat ≃ X) : Nat → WithTop X
  | 0 => ⊤
  | a+1 => ↑(e a)

def key (e : Nat ≃ X) (K p : Nat) : Key K X :=
  toLex fun i => coord e (entry p i.val)
def vec (e : Nat ≃ X) (n f : Nat) := fun i : Fin n => e (entry f i.val)

theorem vec_surj (e : Nat ≃ X) (f : Fin n → X) : ∃ a, vec e n a = f := by
  obtain ⟨a,v⟩ := entry_surj n (e.symm ∘ f)
  exact ⟨a,funext fun i => by simp [vec,v]⟩

theorem coord_inj (e : Nat ≃ X) : Function.Injective (coord e) := by
  rintro (_|a) (_|b) <;> simp [coord]

theorem key_surj (e : Nat ≃ X) (q : Key K X) : ∃ p, key e K p = q := by
  have each (i : Fin K) : ∃ v, coord e v = q i := by
    cases h : q i with
    | top => exact ⟨0,rfl⟩
    | coe x => exact ⟨e.symm x + 1,by simp [coord]⟩
  choose v hv using each
  obtain ⟨p,t⟩ := entry_surj K v
  exact ⟨p,funext fun i => by simp only [key,Pi.toLex_apply,t,hv]⟩

theorem key_eq (e : Nat ≃ X) (p q : Nat) :
    (std K r L E).Equal p q ↔ key e K p = key e K q := by
  simp only [Data.Equal,num_order,arity_nat,value_nat]
  constructor
  · intro h
    exact funext fun i => congrArg (coord e) (h _ i.isLt)
  · intro h i hi
    exact coord_inj e (congrFun h ⟨i,hi⟩)

theorem key_high (e : Nat ≃ X) (p : Nat) :
    (std K r L E).High p ↔ key e K p = PTO.high K X := by
  simp only [Data.High,num_order,arity_nat,value_nat]
  constructor
  · intro h
    exact funext fun i => congrArg (coord e) (h _ i.isLt).symm
  · intro h i hi
    exact (coord_inj e (show coord e (entry p i) = coord e 0 from congrFun h ⟨i,hi⟩)).symm

theorem carry_iff (e : Nat ≃ X) (n f g x y : Nat) :
    (std K r L E).Carry n f g x y ↔
    ∃ t : Option (Fin n), coord e x = (t.map (vec e n f) : WithTop X) ∧
      coord e y = (t.map (vec e n g) : WithTop X) := by
  simp only [Data.Carry,num_order,value_nat]
  change ((0 = x ∧ 0 = y) ∨ ∃ i, i < n ∧ (entry f i).succ = x ∧ (entry g i).succ = y) ↔ _
  constructor
  · rintro (⟨rfl,rfl⟩|⟨i,l,rfl,rfl⟩)
    · exact ⟨none,rfl,rfl⟩
    · exact ⟨some ⟨i,l⟩,rfl,rfl⟩
  · rintro ⟨_|i,a,b⟩
    · exact .inl ⟨(coord_inj e (show coord e x = coord e 0 from a)).symm,
        (coord_inj e (show coord e y = coord e 0 from b)).symm⟩
    · exact .inr ⟨i,i.isLt,(coord_inj e (show coord e x = coord e (entry f i + 1) from a)).symm,
        (coord_inj e (show coord e y = coord e (entry g i + 1) from b)).symm⟩

theorem move_iff (e : Nat ≃ X) (n f g p q : Nat) :
    (std K r L E).Move n f g p q ↔
    ∃ t : Template K n, key e K p = eval t (vec e n f) ∧ key e K q = eval t (vec e n g) := by
  have ev (i : Fin K) (t : Template K n) (x : Nat) :
      eval t (vec e n x) i = ((t i).map (vec e n x) : WithTop X) := by
    simp only [eval,Pi.toLex_apply]
    cases t i <;> rfl
  simp only [Data.Move,num_order,arity_nat,value_nat,carry_iff e]
  constructor
  · intro h
    choose t u v using fun i : Fin K => h i i.isLt
    exact ⟨t,funext fun i => (u i).trans (ev i _ _).symm,
      funext fun i => (v i).trans (ev i _ _).symm⟩
  · rintro ⟨t,a,b⟩ i l
    exact ⟨t ⟨i,l⟩,(congrFun a ⟨i,l⟩).trans (ev _ _ _),
      (congrFun b ⟨i,l⟩).trans (ev _ _ _)⟩

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.move_iff
#print axioms OmegaY.PTO.Sentence.key_surj
