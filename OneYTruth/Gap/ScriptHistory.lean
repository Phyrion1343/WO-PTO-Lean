import OneYTruth.Gap.ScriptGuard

namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct EdgeCode Formula
open HeadClock.OldDef HeadClock.OldDef.Hist

variable {K : ℕ} {Z U O : Type} {V : ℕ → U → U → Prop}
    {mem : Z → Z → Prop} {ρ : Z → O} {J : Lex (Keys K O) → Z → Prop}
    {σ : ℕ → Z} {τ : ℕ → O}

def ords (p : Form K) : ℕ → Form K
  | 0 => p
  | n+1 => .someOrd n (ords p n)

theorem ords_eval (p : Form K) (n : ℕ) :
    (ords p n).eval mem ρ J σ τ ↔
      ∃ u : ℕ → O, p.eval mem ρ J σ (fun i => if i < n then u i else τ i) := by
  induction n generalizing τ with
  | zero =>
    simp only [ords,Nat.not_lt_zero,if_false]
    exact ⟨fun t => ⟨τ,t⟩,fun ⟨_,t⟩ => t⟩
  | succ n ih =>
    simp only [ords,Form.eval,ih]
    have e (x : O) (u : ℕ → O) : (fun i => if i < n then u i else update τ n x i)
        = (fun i => if i < n+1 then update u n x i else τ i) := by
      funext i
      rcases lt_trichotomy i n with a|rfl|a
      · simp [a,a.ne,Nat.lt_succ_of_lt a]
      · simp
      simp [a.ne',Nat.not_lt.mpr a.le,show ¬i < n+1 by omega]
    simp only [e]
    exact ⟨fun ⟨x,u,h⟩ => ⟨_,h⟩,fun ⟨u,h⟩ => ⟨u n,u,by simpa using h⟩⟩

theorem consult (u : Keys K ℕ) (x : ℕ) :
    ∃ q : Form K, ∀ {O Z : Type} {mem : Z → Z → Prop} {ρ : Z → O}
        {J : Lex (Keys K O) → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O},
      q.eval mem ρ J σ τ ↔ J (toLex (ρ ∘ σ ∘ u)) (σ x) := by
  obtain ⟨f,h⟩ := every (fun i => Form.atRank (K:=K) (u i) i.val)
  refine ⟨ords (conj f (.old Fin.val x)) (K+1),?_⟩
  intro O Z mem ρ J σ τ
  simp only [ords_eval,conj_eval,h,Form.eval]
  constructor
  · rintro ⟨v,a,b⟩
    have e : (fun i => if i < K+1 then v i else τ i) ∘ (@Fin.val (K+1)) =
        ρ ∘ σ ∘ u := funext fun i => (a i).symm
    rw [e] at b
    exact b
  intro b
  let v := addr (ρ ∘ σ ∘ u)
  have e (i : Fin (K+1)) : (if i.val < K+1 then v i.val else τ i.val) =
      ρ (σ (u i)) := by simp only [if_pos i.isLt,v,addr,dif_pos i.isLt,comp_apply]
  exact ⟨v,fun i => (e i).symm,by
    rw [show (fun i => if i < K+1 then v i else τ i) ∘ (@Fin.val (K+1)) =
        ρ ∘ σ ∘ u from funext e]
    exact b⟩

def pull {B : Base} (j : Obj B → Z) (ρ : Z → O) (J : Lex (Keys K O) → Z → Prop) :
    Oracle (K+1) B := fun v x => J (toLex (ρ ∘ j ∘ v)) (j x)

theorem compile (p : Code (K+1)) (G : ℕ → ℕ → Form K)
    (e : ℕ → ℕ) (d : ℕ) (b : ∀ i, e i < d) :
    ∃ f : Form K, ∀ {Z O : Type} {B : Base} {mem : Z → Z → Prop}
      {ρ : Z → O} {J : Lex (Keys K O) → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}
      {j : Obj B → Z} {s : ℕ → Obj B}, Injective j →
        (∀ x y, mem (j x) (j y) ↔ Mem (part B.V) x y) → Restricts G mem ρ J j →
        Links j e σ s → (f.eval mem ρ J σ τ ↔ p.eval (pull j ρ J) s) := by
  induction p generalizing e d with
  | basic p m a =>
    obtain ⟨f,h⟩ := pure_script m G (e ∘ a) d (fun i => b _)
    refine ⟨f,?_⟩
    intro Z O B mem ρ J σ τ j s inj r g l
    exact h (s:=s ∘ a) inj r g (fun i => l (a i))
  | read u x =>
    obtain ⟨f,h⟩ := consult (e ∘ u) (e x)
    refine ⟨f,?_⟩
    intro Z O B mem ρ J σ τ j s inj r g l
    simp only [h,Code.eval,pull,comp_def,l _]
  | neg _ ih =>
    obtain ⟨f,h⟩ := ih e d b
    refine ⟨f.imp .bot,?_⟩
    intro Z O B mem ρ J σ τ j s a r g l
    exact not_congr (h a r g l)
  | both _ _ ih jh =>
    obtain ⟨f,h⟩ := ih e d b
    obtain ⟨q,v⟩ := jh e d b
    refine ⟨conj f q,?_⟩
    intro Z O B mem ρ J σ τ j s a r g l
    exact conj_eval.trans (and_congr (h a r g l) (v a r g l))
  | ex _ ih =>
    obtain ⟨f,h⟩ := ih (Hist.cons d e) (d+1) (by
      rintro (_|i)
      · exact Nat.lt_succ_self _
      exact (b i).trans (Nat.lt_succ_self _))
    refine ⟨.someSet d (conj (G d (d+1)) f),?_⟩
    intro Z O B mem ρ J σ τ j s a r g l
    have v (x : Obj B) : Links j (Hist.cons d e) (update σ d (j x)) (Hist.cons x s) := by
      rintro (_|i)
      · exact update_self _ _ _
      exact (update_of_ne (b i).ne _ _).trans (l i)
    simp only [Form.eval,conj_eval,g d _ (Nat.lt_succ_self _),update_self]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,u⟩
      exact ⟨x,(h a r g (v x)).mp u⟩
    rintro ⟨x,u⟩
    exact ⟨_,⟨x,rfl⟩,(h a r g (v x)).mpr u⟩

#print axioms compile
end OmegaY.PTO.Gap.Aux.Script
