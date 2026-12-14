import OneYTruth.Gap.Numerals
import OneYTruth.Gap.GridFormula

/-!
# Pure set formulas for finite assignments

The graph is a set of Kuratowski pairs with exactly the stated domain.
The slot lemmas describe every possible free object variable. They
remain valid when some of the supplied indices coincide.
-/
namespace OmegaY.PTO.Gap.Thin.Pure
open OneY.PairPTO.ACA.Second Formula

private theorem impM {p q : Formula} (a : Matrix false p) (b : Matrix false q) :
    Matrix false (.imp p q) := .neg (.both a (.neg b))

private theorem allM {p : Formula} (x : ℕ) (a : Matrix false p) :
    Matrix false (.all x p) := .neg (.exists' x rfl (.neg a))

private theorem iffM {p q : Formula} (a : Matrix false p) (b : Matrix false q) :
    Matrix false (iffF p q) := .both (impM a b) (impM b a)

private theorem doubleM (z x y : ℕ) : Matrix false (Graph.double z x y) :=
  allM _ (iffM (.mem _ _) (impM (.neg (.eq _ _)) (.eq _ _)))

theorem pair_matrix (z x y : ℕ) : Matrix false (Graph.pair z x y) :=
  .exists' _ rfl (.exists' _ rfl (.both (doubleM _ _ _)
    (.both (doubleM _ _ _) (doubleM _ _ _))))

theorem entry_matrix (f x y : ℕ) : Matrix false (Graph.entry f x y) :=
  .exists' _ rfl (.both (.mem _ _) (pair_matrix _ _ _))

theorem clean_matrix (f w : ℕ) : Matrix false (Graph.clean f w) :=
  allM _ (impM (.mem _ _) (.exists' _ rfl (.exists' _ rfl
    (.both (.mem _ _) (pair_matrix _ _ _)))))

theorem unique_matrix (f x : ℕ) : Matrix false (Graph.uniqueAt f x) :=
  .exists' _ rfl (.both (entry_matrix _ _ _) (allM _
    (impM (entry_matrix _ _ _) (.eq _ _))))

theorem on_matrix (f w : ℕ) : Matrix false (Graph.onDomain f w) :=
  .both (clean_matrix _ _) (allM _ (impM (.mem _ _) (unique_matrix _ _)))

theorem succ_matrix (x y : ℕ) : Matrix false (Check.succOf x y) :=
  allM _ (iffM (.mem _ _) (.neg (.both (.neg (.mem _ _)) (.neg (.eq _ _)))))

theorem pair_slots (z x y i : ℕ) (h : (Graph.pair z x y).free false i) :
    i = z ∨ i = x ∨ i = y := Graph.pair_free z x y i h

theorem entry_slots (f x y i : ℕ) (h : (Graph.entry f x y).free false i) :
    i = f ∨ i = x ∨ i = y := Graph.entry_free f x y i h

theorem on_slots (f w i : ℕ) (h : (Graph.onDomain f w).free false i) :
    i = f ∨ i = w := Graph.onDomain_free f w i h

theorem succ_slots (x y i : ℕ) (h : (Check.succOf x y).free false i) :
    i = x ∨ i = y := by
  simp only [Check.succOf,Formula.all,Formula.imp,iffF,alt,bel,free,true_and,forall_const] at h
  omega

/-- The number-sort restriction on n is supplied by the surrounding
formula. This predicate checks precisely the domain and functionality. -/
def length (v n : ℕ) : Formula := Graph.onDomain v n

theorem length_matrix (v n : ℕ) : Matrix false (length v n) := on_matrix v n

theorem length_slots (v n i : ℕ) (h : (length v n).free false i) :
    i = v ∨ i = n := on_slots v n i h

theorem length_real {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {ρ : ℕ → U} {η : ℕ → U → Prop} (v n : ℕ) :
    (length v n).Real V D ρ η ↔ Graph.OnDomain V (ρ v) (ρ n) :=
  Graph.onDomain_real v n

#print axioms length_matrix
#print axioms length_slots
#print axioms length_real
#print axioms succ_slots

end OmegaY.PTO.Gap.Thin.Pure
