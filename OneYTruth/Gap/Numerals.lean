import OneYTruth.Gap.Delta

/-!
# Internal finite numerals and bookkeeping in the set language

All variables are individual variables. A numeral is an external finite
string of successor tests. The argument of the certificate sentence will
be a variable ranging over the entire internal natural number object.
-/
namespace OmegaY.PTO.Gap.Thin.Check
open OneY.PairPTO.ACA.Second Reduct Formula Function

variable {U : Type} {V : ℕ → U → U → Prop} {σ : ℕ → U}
  {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

def succOf (x y : ℕ) : Formula :=
  let z := x+y+1
  .all z (iffF (bel z y) (alt (bel z x) (.eq z x)))

def numeral : ℕ → ℕ → Formula
  | 0,x => .all (x+1) (.neg (bel (x+1) x))
  | n+1,x => .ex (x+1) (.and (numeral n (x+1)) (succOf (x+1) x))

def Succ (V : ℕ → U → U → Prop) (x y : U) := ∀ z, Mem V z y ↔ Mem V z x ∨ z = x

def NatAt (V : ℕ → U → U → Prop) : ℕ → U → Prop
  | 0,x => ∀ t, ¬Mem V t x
  | n+1,x => ∃ y, NatAt V n y ∧ Succ V y x

theorem succ_real (x y : ℕ) :
    (succOf x y).Real V D σ ζ ↔ Succ V (σ x) (σ y) := by
  simp (disch := omega) only [succOf,Succ,real_all,real_iffF,real_alt,Real,
    bel,Mem,update_self,update_of_ne]

theorem numeral_real (n x : ℕ) :
    (numeral n x).Real V D σ ζ ↔ NatAt V n (σ x) := by
  induction n generalizing x σ with
  | zero => simp (disch := omega) only [numeral,NatAt,real_all,Real,bel,Mem,
      update_self,update_of_ne]
  | succ n ih =>
    simp (disch := omega) only [numeral,NatAt,Real,ih,succ_real,update_self,update_of_ne]

theorem succ_first (x y : ℕ) : (succOf x y).firstOrder := by
  simp [succOf,firstOrder,iffF,alt,Formula.all,Formula.imp,bel]
theorem numeral_first (n x : ℕ) : (numeral n x).firstOrder := by
  induction n generalizing x <;> simp_all [numeral,firstOrder,Formula.all,bel,succ_first]

theorem ext (h : HeadData V) (x y : U) (e : ∀ z, Mem V z x ↔ Mem V z y) : x = y := by
  have w := h.base _ .ext (update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
    update_self,update_of_ne] at w
  exact w e

theorem unique (h : HeadData V) (n : ℕ) {x y : U} (a : NatAt V n x) (b : NatAt V n y) :
    x = y := by
  induction n generalizing x y with
  | zero => exact ext h x y fun z => iff_of_false (a z) (b z)
  | succ n ih =>
    obtain ⟨p,hp,m⟩ := a
    obtain ⟨q,hq,l⟩ := b
    rw [ih hp hq] at m
    exact ext h x y fun z => (m z).trans (l z).symm

theorem in_omega (h : HeadData V) (n : ℕ) : ∃ x, NatAt V n x ∧ NatObj V x := by
  induction n with
  | zero =>
    obtain ⟨x,m,e⟩ := h.least.1.1
    exact ⟨x,e,(h.numbers x).mpr m⟩
  | succ n ih =>
    obtain ⟨x,e,m⟩ := ih
    obtain ⟨y,l,s⟩ := h.least.1.2 x ((h.numbers _).mp m)
    exact ⟨y,⟨x,e,s⟩,(h.numbers _).mpr l⟩

/-- Ordered pair witnesses for the complete clock graphs on the index
ordinal. The three input variables are the grid length, u and t. -/
def onIndices : Formula := (Graph.onDomain 8 2).and (Graph.onDomain 9 2)
theorem onIndices_real :
    onIndices.Real V D σ ζ ↔ Graph.OnDomain V (σ 8) (σ 2) ∧ Graph.OnDomain V (σ 9) (σ 2) :=
  and_congr (Graph.onDomain_real _ _) (Graph.onDomain_real _ _)

theorem onIndices_first : onIndices.firstOrder := ⟨Graph.onDomain_first _ _,Graph.onDomain_first _ _⟩

#print axioms numeral_real
#print axioms in_omega
end OmegaY.PTO.Gap.Thin.Check
