import OneYTruth.WeakTR.Iteration

/-! Serial real relations with class parameters have paths coded by a single real. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {b : Bool} {p : R → R → Prop}

def Single (B : Structure N R O) (E : O) (i : N) :=
  (∃ V, atStage B E i V) ∧
    ∀ U V, atStage B E i U → atStage B E i V → B.read U = B.read V

theorem single_def (E : O) :
    Defined B (one N R O) (Single B E) := by
  have u : Term (one N R O).num id := .inl rfl
  unfold Single
  refine Defined.and (Defined.exR ?_) (Defined.allR ?_)
  · intro Y Δ π f V v
    exact Defined.atClass (Term.const E) (f.num u) v
  intro Y Δ π f U a
  apply Defined.allR
  intro Z Θ ρ g V v
  have t := (f.trans g).num u
  exact (Defined.atClass (Term.const E) t (g.real a)).imp
    ((Defined.atClass (Term.const E) t v).imp (Defined.same (g.real a) v))

def Sequence (B : Structure N R O) (L : R) (f : N → R) :=
  ∀ i j, before B L i j ↔ B.mem j (f i)

theorem single_code (s : Model b B) (A : Numbers B) {E : O}
    (h : ∀ i, Single B E i) :
    ∃ L f, Sequence B L f ∧ ∀ i, atStage B E i (f i) := by
  have d : Binary B (fun i j => ∃ V, atStage B E i V ∧ B.mem j V) := by
    intro X Γ i j a u
    apply Defined.exR
    intro Y Δ π g V v
    exact (Defined.atClass (Term.const E) (g.num a) v).and (Defined.mem (g.num u) v)
  obtain ⟨L,l⟩ := encode s A (p:=fun i j => ∃ V, atStage B E i V ∧ B.mem j V) d
  choose f m using fun i => (h i).1
  refine ⟨L,f,fun i j => (l i j).trans ?_,m⟩
  exact ⟨fun ⟨V,a,t⟩ => Eq.mp (congrFun ((h i).2 V _ a (m i)) j) t,fun t => ⟨_,m i,t⟩⟩

theorem dependent_choice (s : Model true B) (A : Numbers B) (d : RealRel B p)
    (total : ∀ U, ∃ V, p U V) (U : R) :
    ∃ L f, Sequence B L f ∧ B.read (f A.raw.zero) = B.read U ∧
      ∀ i, p (f i) (f (A.raw.S i)) := by
  obtain ⟨c,G,h⟩ := s.selector
  have get (V : R) : ∃ W, Next B G c p V W :=
    h.select s (d _ _ (Term.const V) (.inl rfl)) (total V)
  obtain ⟨E,z,r⟩ := iterate s A (next_def G c d) U
  have t : ∀ i, Single B E i := by
    apply numInd s A (single_def E)
    · exact ⟨⟨U,(z U).mpr rfl⟩,fun V W v w => ((z _).mp v).trans ((z _).mp w).symm⟩
    rintro i ⟨⟨V,v⟩,l⟩
    obtain ⟨W,w⟩ := get V
    refine ⟨⟨W,(r i _).mpr ⟨V,v,w⟩⟩,?_⟩
    intro X Y a u
    obtain ⟨T,m,f⟩ := (r i _).mp a
    obtain ⟨S,n,g⟩ := (r i _).mp u
    exact h.unique f ((next_left s d (l S T n m) Y).mp g)
  obtain ⟨L,f,a,m⟩ := single_code s A t
  refine ⟨L,f,a,(z _).mp (m _),fun i => ?_⟩
  obtain ⟨V,v,w⟩ := (r i _).mp (m _)
  exact (d.left s ((t i).2 V _ v (m i)) _).mp w.1

#print axioms dependent_choice

end OneY.WeakTR.Source
