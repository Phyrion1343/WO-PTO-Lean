import OneYTruth.Gap.AuxComplete
import OneYTruth.Gap.Operational

/-! The arithmetic fragment of the auxiliary language and the exact WO
challenge. Real names are not required to be extensional or unique. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace F
def numbers : Formula → F K r m
  | .eq i j => .atom (.numEq i j)
  | .rel t i j => .atom (.test t i j)
  | .mem i j => .atom (.mem i j)
  | .neg p => (numbers p).neg
  | .and p q => (numbers p).both (numbers q)
  | .ex i p => ex .num i (numbers p)
  | .exSet j p => ex .set j (numbers p)

def either (p q : F K r m) := p.neg.imp q

def bundle {n : ℕ} (p : Fin n → F K r m) : F K r m :=
  (List.ofFn p).foldr both bot.neg

variable (B : Frame K r m N R O) (v : Val N R O)

theorem either_real (p q : F K r m) :
    B.holds v (either p q) ↔ B.holds v p ∨ B.holds v q := by
  simp [either,Frame.holds,imp_iff_not_or]

theorem bundle_real {n : ℕ} (p : Fin n → F K r m) :
    B.holds v (bundle p) ↔ ∀ i, B.holds v (p i) := by
  have h (l : List (F K r m)) : B.holds v (l.foldr both bot.neg) ↔ ∀ a ∈ l, B.holds v a := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  unfold bundle
  rw [h]
  simp

end F

namespace Frame
variable (B : Frame K r m N R O)

def read (a : R) : N → Prop := fun n => B.mem n a
def sets (P : N → Prop) := ∃ a, B.read a = P

theorem admits (a : R) : B.sets (B.read a) := ⟨a,rfl⟩

theorem numbers (e : ∀ x y, B.eqN x y ↔ x = y) (p : Formula) (v : Val N R O) :
    B.holds v (F.numbers p) ↔ p.Real B.test B.sets v.num (B.read ∘ v.real) := by
  induction p generalizing v with
  | eq => exact e _ _
  | rel | mem => rfl
  | neg _ ih => exact not_congr (ih _)
  | and p q left right => exact (F.holds_both _ _ _ _).trans (and_congr (left _) (right _))
  | ex i p ih =>
    rw [F.numbers,F.ex_num,Formula.Real]
    exact exists_congr fun _ => ih _
  | exSet i p ih =>
    rw [F.numbers,F.ex_set,Formula.Real]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨_,B.admits a,by rw [← comp_update]; exact (ih _).mp h⟩
    · rintro ⟨_,⟨a,rfl⟩,h⟩
      rw [← comp_update] at h
      exact ⟨a,(ih _).mpr h⟩

theorem valid_numbers [Nonempty O] (e : ∀ x y, B.eqN x y ↔ x = y) (p : Formula) :
    B.valid (F.numbers p) ↔ Valid B.test B.sets p := by
  constructor
  · intro h σ η a
    choose f hf using a
    have w : B.read ∘ f = η := funext hf
    rw [← w]
    exact (B.numbers e _ ⟨σ,f,fun _ => Classical.arbitrary O⟩).mp (h _)
  · intro h v
    exact (B.numbers e _ _).mpr (h _ _ fun _ => B.admits _)

theorem challenge (e : ∀ x y, B.eqN x y ↔ x = y) (v : Val N R O) (P : Presentation) :
    B.holds v (F.numbers (inductionOn (indexOf P.index))) ↔
      Induct B.sets (B.test (indexOf P.index)) :=
  (B.numbers e _ v).trans (real_inductionOn _ _ _)

theorem agreement (e : ∀ x y, B.eqN x y ↔ x = y) (A : Declared.Order)
    (truth : ∀ p, numberTruth p → B.valid (F.numbers p)) (v : Val N R O) :
    B.test (indexOf A.full.index) = Declared.padded B.test A.dom A.rel := by
  funext x y
  let u : Val N R O := { v with num := update (fun _ => x) 1 y }
  have h := (B.numbers e _ u).mp (truth _ A.truth u)
  rw [Declared.agrees_real] at h
  exact propext (by simpa [u] using h)

end Frame

def target (P : Presentation) : Context K r m :=
  [⟨false,0,F.numbers (inductionOn (indexOf P.index))⟩]

#print axioms Frame.valid_numbers
#print axioms Frame.agreement
#print axioms Frame.challenge
end OmegaY.PTO.Gap.Aux
