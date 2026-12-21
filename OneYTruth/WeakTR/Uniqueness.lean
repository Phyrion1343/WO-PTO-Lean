import OneYTruth.WeakTR.Parameters

/-! Least disagreements, extensional histories and uniqueness along internal well-orders. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable {D L : R} {c : Bool}

theorem minimum {p : N → Prop} (w : InternalWF B D L) (h : B.sets p)
    (a : ∃ i, B.mem i D ∧ p i) :
    ∃ i, B.mem i D ∧ p i ∧ ∀ j, B.mem j D → before B L j i → ¬p j := by
  obtain ⟨S,rfl⟩ := h
  obtain ⟨i,d,g,v⟩ := w S a
  exact ⟨i,d,g,fun j b l f => v j b f l⟩

theorem induction [Nonempty N] {p : N → Prop} (s : Model c B) (w : InternalWF B D L)
    (h : Defined B (one N R O) p)
    (a : ∀ i, B.mem i D → (∀ j, B.mem j D → before B L j i → p j) → p i) :
    ∀ i, B.mem i D → p i := by
  intro i d
  by_contra f
  obtain ⟨j,e,g,t⟩ := minimum w (h.neg.close s) ⟨i,d,f⟩
  exact g (a j e fun k b l => Classical.byContradiction (t k b l))

theorem Low.changeClass {p : Form} (l : Low p) (v w : Val N R O)
    (n : v.num = w.num) (a : v.real = w.real)
    (o : ∀ k i X, atStage B (v.ord k) i X ↔ atStage B (w.ord k) i X) :
    B.holds v p ↔ B.holds w p := by
  induction l generalizing v w with
  | bot => rfl
  | equ | tst | bit => simp [n,a]
  | occ Z i X => rw [read_occ,read_occ,n,a]; exact o _ _ _
  | imp _ _ u t => exact imp_congr (u _ _ n a o) (t _ _ n a o)
  | num i _ ih =>
    rw [Frame.holds,Frame.holds]
    exact forall_congr' fun x => ih _ _ (by simp [n]) a o
  | real i _ ih =>
    rw [Frame.holds,Frame.holds]
    exact forall_congr' fun x => ih _ _ n (by simp [a]) o

def StepRule (B : Structure N R O) (p : N → R → O → Prop) :=
  Defined B (three N R O) (fun x => p x.1 x.2.1 x.2.2)

theorem StepRule.ext {p : N → R → O → Prop} (h : StepRule B p)
    (i : N) (X : R) {H G : O} (e : ∀ j Y, atStage B H j Y ↔ atStage B G j Y) :
    p i X H ↔ p i X G := by
  obtain ⟨q,n,a,b,l,u,v,w,t⟩ := h
  refine (t (i,X,H)).symm.trans ((l.changeClass _ _ ?_ ?_ ?_).trans (t (i,X,G)))
  · funext k
    rcases u k with f|⟨_,f⟩
    · change n k = Prod.fst at f
      simp [env,f]
    exact (f _).trans (f _).symm
  · funext k
    rcases v k with f|⟨_,f⟩
    · change a k = (fun x => x.2.1) at f
      simp [env,f]
    exact (f _).trans (f _).symm
  intro k j Y
  change atStage B (b k (i,X,H)) j Y ↔ atStage B (b k (i,X,G)) j Y
  rcases w k with f|⟨_,f⟩
  · change b k = (fun x => x.2.2) at f
    rw [f]
    exact e _ _
  rw [f,f]

def Solution (B : Structure N R O) (D L : R) (p : N → R → O → Prop) (E : O) :=
  ∀ i, ∃ H, Earlier B D L E i H ∧ ∀ X, atStage B E i X ↔ B.mem i D ∧ p i X H

variable [Nonempty N] [Nonempty R]
omit [Nonempty N] in
theorem same_def (E F : O) :
    Defined B (one N R O) (fun i => ∀ X, atStage B E i X ↔ atStage B F i X) := by
  apply Defined.allR
  intro Y Γ π m X x
  have u : Term Γ.num π := m.num (a:=id) (.inl rfl)
  exact (Defined.atClass (Term.const E) u x).iff (Defined.atClass (Term.const F) u x)

theorem unique {p : N → R → O → Prop} {E F : O} (s : Model c B)
    (w : InternalWF B D L) (d : StepRule B p)
    (a : Solution B D L p E) (b : Solution B D L p F) :
    ∀ i X, atStage B E i X ↔ atStage B F i X := by
  have g (i) (ih : ∀ j, B.mem j D → before B L j i →
      ∀ Y, atStage B E j Y ↔ atStage B F j Y) :
      ∀ X, atStage B E i X ↔ atStage B F i X := by
    obtain ⟨H,u,r⟩ := a i
    obtain ⟨G,v,t⟩ := b i
    have h (j Y) : atStage B H j Y ↔ atStage B G j Y := by
      rw [u,v]
      exact and_congr_right fun e => and_congr_right fun l => ih j e l Y
    intro X
    rw [r,t,d.ext i X h]
  have ind := induction s w (same_def E F) fun i _ => g i
  exact fun i => g i fun j l _ => ind j l

theorem unique_exists [Nonempty O] {p : N → R → O → Prop}
    (s : Model c B) (w : InternalWO B D L) (d : StepRule B p) :
    ∃ E, Solution B D L p E ∧ ∀ F, Solution B D L p F →
      ∀ i X, atStage B E i X ↔ atStage B F i X := by
  obtain ⟨E,a⟩ := Defined.solve (p:=p) d s w
  exact ⟨E,a,fun _ => unique s w.2 d a⟩

#print axioms unique_exists

end OneY.WeakTR.Source
