import OneYTruth.Gap.ScriptPure

namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct EdgeCode Formula SetTree.Build Thin.Truth

variable {K : ℕ} {Z U O : Type} {V : ℕ → U → U → Prop}
    {mem : Z → Z → Prop} {ρ : Z → O} {J : Lex (Keys K O) → Z → Prop}
    {σ : ℕ → Z} {τ : ℕ → O}

def guardFormula : Formula :=
  .ex 0 (.ex 1 (.ex 2 (.and (Levels.history checks) (bel 3 2))))

theorem guardMatrix : Matrix false guardFormula :=
  Val.ex_matrix _ (Val.ex_matrix _ (Val.ex_matrix _ (.both
    (Levels.Syntax.history_matrix _) (.mem _ _))))

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    {A : SetTree.Arithmetic W D}

theorem guard_iff (s : ℕ → SetTree.Obj A) :
    Sat (SetTree.V A) guardFormula s ↔ L (s 3) := by
  simp (disch := decide) only [Sat,guardFormula,Real,bel,
    Levels.history_real (checked _),update_self,update_of_ne]
  constructor
  · rintro ⟨i,g,a,r,h⟩
    obtain ⟨d,t,l⟩ := r.2.2.2.2
    exact ⟨i,a,d,t,⟨i,g,a,r,l⟩,h⟩
  intro h
  obtain ⟨i,g,a,_,_,_,r,v⟩ := complete_L A _ h
  exact ⟨i,g,a,r,v⟩

def totalGuard (K : ℕ) (i _ : ℕ) : Form K := .eq i i

theorem groundGuard (K : ℕ) :
    ∃ G : ℕ → ℕ → Form K, ∀ {O N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
        {A : SetTree.Arithmetic W D} {ρ : SetTree.Obj A → O}
        {J : Lex (Keys K O) → SetTree.Obj A → Prop},
        ∀ i d, i < d → ∀ σ τ, (G i d).eval SetTree.mem ρ J σ τ ↔ L (σ i) := by
  classical
  have aux (i d : ℕ) : ∃ f : Form K, ∀ {O N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
        {A : SetTree.Arithmetic W D} {ρ : SetTree.Obj A → O}
        {J : Lex (Keys K O) → SetTree.Obj A → Prop},
        i < d → ∀ σ τ, f.eval SetTree.mem ρ J σ τ ↔ L (σ i) := by
    obtain ⟨f,h⟩ := pure_script guardMatrix (totalGuard K) (fun _ => i) (i+1)
      (fun _ => Nat.lt_succ_self _)
    refine ⟨f,?_⟩
    intro O N W D A ρ J l σ τ
    have g : Restricts (totalGuard K) SetTree.mem ρ J (@id (SetTree.Obj A)) :=
      fun i _ _ σ τ => ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
    exact (h (V:=SetTree.V A) (τ:=τ) (s:=fun _ => σ i) injective_id
      (fun _ _ => Iff.rfl) g (fun _ => rfl)).trans (guard_iff _)
  exact ⟨fun i d => (aux i d).choose,fun {_ _ _ _ _ _ _} i d => (aux i d).choose_spec⟩

theorem every {I : Type} [Fintype I] (f : I → Form K) :
    ∃ q : Form K, ∀ {O Z : Type} {mem : Z → Z → Prop} {ρ : Z → O}
        {J : Lex (Keys K O) → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O},
      q.eval mem ρ J σ τ ↔ ∀ i, (f i).eval mem ρ J σ τ := by
  classical
  have a (s : Finset I) :
      ∃ q : Form K, ∀ {O Z : Type} {mem : Z → Z → Prop} {ρ : Z → O}
          {J : Lex (Keys K O) → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O},
        q.eval mem ρ J σ τ ↔ ∀ i ∈ s, (f i).eval mem ρ J σ τ := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨.eq 0 0,?_⟩
      intros; simp [Form.eval]
    | @insert i t _ ih =>
      obtain ⟨p,h⟩ := ih
      refine ⟨conj (f i) p,?_⟩
      intros; simp only [conj_eval,h,Finset.forall_mem_insert]
  obtain ⟨q,l⟩ := a Finset.univ
  exact ⟨q,by intros; simpa only [Finset.mem_univ,forall_const] using l⟩

end OmegaY.PTO.Gap.Aux.Script
