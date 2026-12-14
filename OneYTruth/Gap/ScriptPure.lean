import OneYTruth.Gap.AuxRecursor
import OneYTruth.Gap.SetTreeCondense
import OneYTruth.Gap.HistSort

/-! Relativization to the image of a membership embedding. -/
namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct EdgeCode Formula

variable {K : ℕ} {Z U O : Type} {V : ℕ → U → U → Prop}
    {mem : Z → Z → Prop} {ρ : Z → O} {J : Lex (Keys K O) → Z → Prop}
    {σ : ℕ → Z} {τ : ℕ → O}

def conj (p q : Form K) := ((p.imp (q.imp .bot)).imp .bot)

theorem conj_eval {p q : Form K} : (conj p q).eval mem ρ J σ τ ↔
    p.eval mem ρ J σ τ ∧ q.eval mem ρ J σ τ := by
  simp only [conj,Form.eval]
  tauto

def Restricts (G : ℕ → ℕ → Form K) (mem : Z → Z → Prop) (ρ : Z → O)
    (J : Lex (Keys K O) → Z → Prop) (j : U → Z) :=
  ∀ i d, i < d → ∀ σ τ, (G i d).eval mem ρ J σ τ ↔ ∃ x, j x = σ i

def Links (j : U → Z) (e : ℕ → ℕ) (σ : ℕ → Z) (s : ℕ → U) :=
  ∀ i, σ (e i) = j (s i)

theorem Links.put {j : U → Z} {e : ℕ → ℕ} {s : ℕ → U}
    (h : Links j e σ s) (i d : ℕ) (b : ∀ n, e n < d) (x : U) :
    Links j (update e i d) (update σ d (j x)) (update s i x) := by
  intro n
  by_cases l : n = i
  · subst n; simp
  simp only [update_of_ne l,update_of_ne (b n).ne,h n]

theorem pure_script {p : Formula} (m : Matrix false p) (G : ℕ → ℕ → Form K)
    (e : ℕ → ℕ) (d : ℕ) (b : ∀ i, e i < d) :
    ∃ f : Form K, ∀ {Z U O : Type} {V : ℕ → U → U → Prop} {mem : Z → Z → Prop}
      {ρ : Z → O} {J : Lex (Keys K O) → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}
      {j : U → Z} {s : ℕ → U}, Injective j →
        (∀ x y, mem (j x) (j y) ↔ Mem V x y) → Restricts G mem ρ J j →
        Links j e σ s → (f.eval mem ρ J σ τ ↔ Sat V p s) := by
  have fresh {e : ℕ → ℕ} {d : ℕ} (b : ∀ i, e i < d) (i n) : update e i d n < d+1 := by
    by_cases l : n = i
    · subst n; simp
    rw [update_of_ne l]; exact (b n).trans (Nat.lt_succ_self _)
  induction m generalizing e d with
  | eq i o =>
    refine ⟨.eq (e i) (e o),?_⟩
    intro Z U O V mem ρ J σ τ j s a r g l
    simp only [Form.eval,l _,a.eq_iff,Sat,Real]
  | mem i o =>
    refine ⟨.mem (e i) (e o),?_⟩
    intro Z U O V mem ρ J σ τ j s a r g l
    simp only [Form.eval,l _,r]; rfl
  | neg _ ih =>
    obtain ⟨f,h⟩ := ih e d b
    refine ⟨f.imp .bot,?_⟩
    intro Z U O V mem ρ J σ τ j s a r g l
    exact not_congr (h a r g l)
  | both _ _ ih jh =>
    obtain ⟨f,h⟩ := ih e d b
    obtain ⟨q,v⟩ := jh e d b
    refine ⟨conj f q,?_⟩
    intro Z U O V mem ρ J σ τ j s a r g l
    exact conj_eval.trans (and_congr (h a r g l) (v a r g l))
  | @exists' p i _ _ ih =>
    obtain ⟨f,h⟩ := ih _ _ (fresh b i)
    refine ⟨.someSet d (conj (G d (d+1)) f),?_⟩
    intro Z U O V mem ρ J σ τ j s a r g l
    simp only [Form.eval,conj_eval,g d _ (Nat.lt_succ_self _),update_self]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,u⟩
      exact ⟨x,(h a r g (l.put i d b x)).mp u⟩
    rintro ⟨x,u⟩
    exact ⟨_,⟨x,rfl⟩,(h a r g (l.put i d b x)).mpr u⟩
  | @bd p i o ne _ ih =>
    obtain ⟨f,h⟩ := ih _ _ (fresh b i)
    refine ⟨.someSet d (conj (G d (d+1)) (conj (.mem d (e o)) f)),?_⟩
    intro Z U O V mem ρ J σ τ j s a r g l
    simp only [Form.eval,conj_eval,g d _ (Nat.lt_succ_self _),update_self,update_of_ne (b o).ne,
      l o,Sat,bounded,bel,Real,update_of_ne ne.symm]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,m,u⟩
      exact ⟨x,(r _ _).mp m,(h a r g (l.put i d b x)).mp u⟩
    rintro ⟨x,m,u⟩
    exact ⟨_,⟨x,rfl⟩,(r _ _).mpr m,(h a r g (l.put i d b x)).mpr u⟩

end OmegaY.PTO.Gap.Aux.Script
