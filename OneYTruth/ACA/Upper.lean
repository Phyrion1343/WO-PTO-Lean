import OneYTruth.ACA.Comprehension
import OneYTruth.PairPTO

/-! The single-WO upper bound and a simultaneous upper bound for external
schemes. The theorem applies to every choice of sound number axioms,
including recursively axiomatized subtheories. -/
namespace OneY.PairPTO.ACA.Second
open Calibration Ordinal
open scoped Ordinal

inductive Base (B : Set Formula) : Formula → Prop where
  | number {p} : p ∈ B → Base B p
  | induction : Base B (inductionOn lessIndex)
  | comp {p : Formula} {x X} : p.arith → ¬p.free true X → Base B (comprehension x X p)

def theory (B : Set Formula) := calculus (Base B) wo

def Correct (B : Set Formula) := ∀ p ∈ B, numberTruth p

/-- An auxiliary extension containing all true first-order sentences in
the program language. This is not the recursively axiomatized base. -/
def arithmeticTruth := theory numberTruth

variable {B : Set Formula} {e : Ord} {i : Nat} {Γ : Set Formula}

theorem base_valid (h : Correct B) (M : Separation e i) (w : ω ≤ e) :
    ∀ p, Base B p → Valid M.W (Definable M.W M.P) p := by
  letI := M.inhabited
  intro _ m
  cases m with
  | number b => exact number_valid M.sound (h _ b)
  | induction => exact induction_valid (M.small _ (natural_ranked w))
  | comp a f => exact comprehension_valid _ a f

theorem omega_otp (A : Presentation) : ω ≤ A.otp := by
  letI := A.wo
  change ω ≤ type A.lt
  rw [← Ordinal.aleph0_le_card,card_type,Cardinal.mk_nat]

theorem obstruction (h : Correct B) (w : ω ≤ e) (T : Presentation)
    (p : Proven (theory B) Γ T)
    (models : ∀ M : Separation e (indexOf T.index),
      ∀ φ ∈ Γ, Valid M.W (Definable M.W M.P) φ) :
    T.otp ≤ epsilonAbove e := by
  by_contra! big
  obtain ⟨M⟩ := separate T big
  letI := M.inhabited
  exact M.fails (valid_induction (sound p (base_valid h M w) (models M)))

/-- Uniform in the given program, requiring no computable comparison
with a preferred ordinal notation and no instance of a bridge theorem. -/
theorem single_upper (h : Correct B) (A : Presentation) :
    epsilonAbove A.otp ∈ upperBounds (spectrum (theory B) {wo A.index}) := by
  rintro _ ⟨T,p,rfl⟩
  apply obstruction h (omega_otp A) T p
  rintro M _ e
  rw [Set.mem_singleton_iff.mp e]
  exact induction_valid (M.small _ (presented_ranked A le_rfl))

theorem upper_all (h : Correct B) (C : Nat → Presentation) :
    upper (theory B) C := fun n => single_upper h (C n)

theorem truth_correct : Correct numberTruth := fun _ p => p

theorem truth_upper (C : Nat → Presentation) : upper arithmeticTruth C :=
  upper_all truth_correct C

/-- Only the finitely many extra hypotheses of the given proof have to
hold in the separating model. -/
def Realized (F : Nat → Formula) (C : Nat → Presentation) :=
  ∀ {b : Ord} {j : Nat} (M : Separation b j) (n : Nat), (C n).otp ≤ b →
    Valid M.W (Definable M.W M.P) (F n)

theorem find_bound {F : Nat → Formula} (C : Nat → Presentation)
    {t : Set Formula} (fin : t.Finite) (s : t ⊆ Set.range F) :
    ∃ m, ∀ φ ∈ t, ∃ n, F n = φ ∧ (C n).otp ≤ (C m).otp := by
  induction t, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a t _ _ ih =>
    obtain ⟨m,h⟩ := ih ((Set.subset_insert _ _).trans s)
    obtain ⟨n,rfl⟩ := s (Set.mem_insert _ _)
    have recv : ∃ l, (C m).otp ≤ (C l).otp ∧ (C n).otp ≤ (C l).otp := by
      rcases le_total (C m).otp (C n).otp with e | e
      · exact ⟨n,e,le_rfl⟩
      · exact ⟨m,le_rfl,e⟩
    obtain ⟨l,u,v⟩ := recv
    refine ⟨l,?_⟩
    intro φ j
    rcases Set.mem_insert_iff.mp j with rfl | a
    · exact ⟨_,rfl,v⟩
    obtain ⟨k,i,b⟩ := h _ a
    exact ⟨k,i,b.trans u⟩

theorem proof_bound {F : Nat → Formula} {C : Nat → Presentation}
    (h : Correct B) (sat : Realized F C) (T : Presentation)
    (pr : Proven (theory B) (Set.range F) T) :
    ∃ n, T.otp ≤ epsilonAbove (C n).otp := by
  obtain ⟨t,fin,s,d⟩ := Derives.support pr
  obtain ⟨m,b⟩ := find_bound C fin s
  refine ⟨m,obstruction h (omega_otp (C m)) T d ?_⟩
  intro M φ u
  obtain ⟨n,rfl,l⟩ := b φ u
  exact sat M n l

theorem scheme_bound {F : Nat → Formula} {C : Nat → Presentation} {a : Ord}
    (h : Correct B) (sat : Realized F C)
    (bound : ∀ n, epsilonAbove (C n).otp ≤ a) :
    a ∈ upperBounds (spectrum (theory B) (Set.range F)) := by
  rintro _ ⟨T,p,rfl⟩
  obtain ⟨n,u⟩ := proof_bound h sat T p
  exact u.trans (bound n)

theorem wo_realized (C : Nat → Presentation) :
    Realized (fun n => wo (C n).index) C := by
  intro b j M n h
  exact induction_valid (M.small _ (presented_ranked (C n) h))

theorem wo_lub (h : Correct B) (C : Nat → Presentation)
    (lub : IsLUB (Set.range fun n => (C n).otp) alpha)
    (b : ∀ n, epsilonAbove (C n).otp ≤ alpha) :
    IsLUB (spectrum (theory B) (Set.range fun n => wo (C n).index)) alpha := by
  refine ⟨scheme_bound h (wo_realized C) b,fun a u => lub.2 ?_⟩
  rintro _ ⟨n,rfl⟩
  exact u ⟨C n,Derives.hyp ⟨n,rfl⟩,rfl⟩

theorem wo_exact (h : Correct B) (C : Nat → Presentation)
    (lub : IsLUB (Set.range fun n => (C n).otp) alpha)
    (b : ∀ n, epsilonAbove (C n).otp ≤ alpha) :
    woPTO (theory B) (Set.range fun n => wo (C n).index) = alpha :=
  (wo_lub h C lub b).csSup_eq ⟨_,C 0,Derives.hyp ⟨0,rfl⟩,rfl⟩

theorem pair_epsilon_le (n : Nat) : epsilonAbove (pair n).otp ≤ alpha := by
  rw [pair_type]
  exact epsilon_lub.1 ⟨n,rfl⟩

theorem indexed_orders (h : Correct B) :
    woPTO (theory B) (Set.range fun n => wo (pair n).index) =
      type OneY.Numeric.GeneratedLt ∧
    woPTO (theory B) (Set.range fun n => wo (geom n).index) =
      type OneY.Numeric.GeneratedLt :=
  ⟨wo_exact h pair pair_cofinal pair_epsilon_le,
    wo_exact h geom geom_cofinal (fun n => (geom_epsilon_lt n).le)⟩

end OneY.PairPTO.ACA.Second

#print axioms OneY.PairPTO.ACA.Second.single_upper
#print axioms OneY.PairPTO.ACA.Second.truth_upper
#print axioms OneY.PairPTO.ACA.Second.proof_bound
#print axioms OneY.PairPTO.ACA.Second.indexed_orders
