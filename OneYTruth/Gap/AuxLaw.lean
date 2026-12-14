import OneYTruth.Gap.AuxTheory

/-! Read equality, compatibility and order from the auxiliary axioms.
These are consequences of a named model, including for calls whose
parameters contain repetitions. Real names are kept unchanged. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

structure Lawful (B : Frame K r m N R O) : Prop where
  n : Equivalence B.eqN
  test : ∀ t x y z w, B.eqN x y → B.eqN z w → (B.test t x z ↔ B.test t y w)
  mem : ∀ x y X, B.eqN x y → (B.mem x X ↔ B.mem y X)
  o : Equivalence B.eqO
  lt : ∀ x y z w, B.eqO x y → B.eqO z w → (B.lt x z ↔ B.lt y w)
  ir : ∀ x, ¬B.lt x x
  tr : ∀ x y z, B.lt x y → B.lt y z → B.lt x z
  total : ∀ x y, B.lt x y ∨ B.eqO x y ∨ B.lt y x
  later : ∀ x, ∃ y, B.lt x y
  call : ∀ (j : Fin r) (u v : Keys K O) (a b : Args m N R O), a.real = b.real → (∀ i, B.eqO (u i) (v i)) →
      (∀ i, B.eqN (a.num i) (b.num i)) → (∀ i, B.eqO (a.ord i) (b.ord i)) →
      (B.rel j u a ↔ B.rel j v b)

theorem Models.lawful {S : Signature K r m} {B : Named K r m} (m₀ : Models B (theory S)) :
    Lawful B := by
  have l {p} (h : Law p) : B.valid p := m₀ _ (Axiom.law h)
  refine ⟨⟨fun x => l (.nrefl x) Val.ident,fun {x y} => l (.nsym x y) Val.ident,
    fun {x y z} => l (.ntrans x y z) Val.ident⟩,?_,?_,
    ⟨fun x => l (.orefl x) Val.ident,fun {x y} => l (.osym x y) Val.ident,
    fun {x y z} => l (.otrans x y z) Val.ident⟩,?_,fun x => l (.irrefl x) Val.ident,
    fun x y z => l (.trans x y z) Val.ident,?_,?_,?_⟩
  · intro t x y z w e f
    exact (F.holds_iff _ _ _ _).mp (l (.test t x y z w) Val.ident e f)
  · intro x y X e
    exact (F.holds_iff _ _ _ _).mp (l (.mem x y X) Val.ident e)
  · intro x y z w e f
    exact (F.holds_iff _ _ _ _).mp (l (.below x y z w) Val.ident e f)
  · intro x y
    have h := l (.trichotomy x y) Val.ident
    rw [F.either_real,F.either_real] at h
    exact h
  · intro x
    have h := l (.later x (x+1) (by omega)) Val.ident
    rw [F.ex_ord] at h
    simpa [Frame.holds,Frame.atom,Val.ident] using h
  · intro j u v a b er eo en ep
    have h := l (.calls j u v a b er) Val.ident
    simp only [F.congrCall,Frame.holds,F.bundle_real,F.holds_iff] at h
    exact h eo en ep

namespace Lawful
variable {B : Frame K r m N R O} (h : Lawful B)

def ns : Setoid N := ⟨B.eqN,h.n⟩
def os : Setoid O := ⟨B.eqO,h.o⟩
abbrev Num := Quotient h.ns
abbrev Ord := Quotient h.os

def num : N → h.Num := Quotient.mk h.ns
def ord : O → h.Ord := Quotient.mk h.os

theorem num_eq {x y : N} : h.num x = h.num y ↔ B.eqN x y :=
  ⟨Quotient.exact,@Quotient.sound N h.ns x y⟩
theorem ord_eq {x y : O} : h.ord x = h.ord y ↔ B.eqO x y :=
  ⟨Quotient.exact,@Quotient.sound O h.os x y⟩
theorem num_out (x : N) : B.eqN x (h.num x).out :=
  h.num_eq.mp (Quotient.out_eq _).symm
theorem ord_out (x : O) : B.eqO x (h.ord x).out :=
  h.ord_eq.mp (Quotient.out_eq _).symm

noncomputable def norm : Frame K r m h.Num R h.Ord where
  eqN := Eq
  test t x y := B.test t x.out y.out
  mem x X := B.mem x.out X
  eqO := Eq
  lt x y := B.lt x.out y.out
  rel j u a := B.rel j (Quotient.out ∘ u) ⟨Quotient.out ∘ a.num,a.real,Quotient.out ∘ a.ord⟩

theorem ord_lt (x y : O) : h.norm.lt (h.ord x) (h.ord y) ↔ B.lt x y :=
  (h.lt _ _ _ _ (h.ord_out x) (h.ord_out y)).symm

@[instance_reducible] noncomputable def order : LinearOrder h.Ord := by
  classical
  letI s : IsStrictTotalOrder h.Ord h.norm.lt := {
    irrefl x := h.ir _
    trans x y z := h.tr _ _ _
    trichotomous x y l r := by
      have e := ((h.total x.out y.out).resolve_left l).resolve_right r
      exact (Quotient.out_eq x).symm.trans ((h.ord_eq.mpr e).trans (Quotient.out_eq y)) }
  exact linearOrderOfSTO h.norm.lt

theorem lt_iff (x y : h.Ord) :
    letI := h.order
    x < y ↔ h.norm.lt x y := Iff.rfl
end Lawful
#print axioms Models.lawful
#print axioms Lawful.order
end OmegaY.PTO.Gap.Aux
