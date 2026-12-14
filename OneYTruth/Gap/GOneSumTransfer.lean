import OneYTruth.Gap.GOneSumLaw

/-! The induction predicate for the outer sum quantifies over a complete
fiber. This predicate and the restriction to each fiber belong to the
model's collection of sets by ordinary arithmetic comprehension. -/
namespace OmegaY.PTO.Gap.GOneSum
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal

variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem induction_sum {J L : ℕ} (m : ModelOf numberTruth W D) (S : Raw W)
    (pred : ∀ i, i = S.zero ∨ ∃ j, S.S j = i) (j : standard J = cmp) (l : standard L = within)
    (blocks : ∀ r, Induct D (fun x y => W L (S.pair r x) y)) :
    Induct D (W J) := by
  intro P h step
  have tr := m.transfer P
  have split (u : N) : u = S.zero ∨ ∃ r x, u = cell S r x := by
    rcases pred u with e|⟨v,rfl⟩
    · exact .inl e
    exact .inr ⟨S.left v,S.right v,by rw [cell,S.pair_unpair]⟩
  have all (r : N) : ∀ x, P (cell S r x) := by
    refine m.ti _ (m.closed h (row_def S)) ?_ r
    intro s prev
    have d := (Definable.predicate W P).subst
      ((cell_def S).comp (DefFn.const W P s) (DefFn.id W P))
    apply blocks s _ (m.closed h d)
    intro y small
    apply step
    intro v lv
    rcases split v with rfl|⟨i,x,rfl⟩
    · exact (bottom_excluded tr S j _ lv).elim
    rcases earlier tr S j l i s x y lv with e|⟨rfl,e⟩
    · exact prev i e x
    exact small x e
  intro u
  rcases split u with rfl|⟨s,y,rfl⟩
  · apply step
    intro v l
    rcases split v with rfl|⟨r,x,rfl⟩
    · exact (bottom_excluded tr S j _ l).elim
    exact all r x
  exact all s y

def BlockInduction : Prop :=
  ∀ {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop},
    ModelOf numberTruth W D → Valid W D GOneCalc.statement → ∀ (S : Raw W) (L : ℕ),
    (∀ r x y, standard L (Nat.pair r x) y ↔ (Calibration.pair r).lt x y) →
    ∀ r, Induct D (fun x y => W L (S.pair r x) y)

theorem proof (b : BlockInduction) {A : Presentation} (e : A.lt = cmp) :
    Proven arithmeticTruth {GOneCalc.statement} A := by
  apply complete
  intro N _ W D non base hyp
  let m : ModelOf numberTruth W D := ⟨non,base⟩
  obtain ⟨S,_,_,_,pred⟩ := (Sentence.raw_of_truth m).raw
  obtain ⟨L,l⟩ := (m.transfer (fun _ => False)).pr (r:=within) within_pr
  have eq (r x y : ℕ) : standard L (Nat.pair r x) y ↔ (Calibration.pair r).lt x y := by
    simp [l,within]
  exact induction_valid (induction_sum m S pred ((standard_order A).trans e) l
    (b m (hyp _ rfl) S L eq))

theorem strong (b : BlockInduction) : ∃ P : Presentation, NoSearch P.index ∧
    Proven strongBase {GOneCalc.statement} P ∧ alpha < P.otp := by
  obtain ⟨A,n,e⟩ := presentation
  obtain ⟨P,s,d,g⟩ := strong_cofinal n (proof b e)
  have a : A.otp = type cmp := by
    cases A
    cases e
    rfl
  exact ⟨P,s,d,lower.trans_le (a.symm.le.trans g)⟩

#print axioms proof
#print axioms strong
end OmegaY.PTO.Gap.GOneSum
