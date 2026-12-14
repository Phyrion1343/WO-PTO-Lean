import OneYTruth.Gap.ScriptHistory
import OneYTruth.Gap.HistRec

namespace OmegaY.PTO.Gap.Aux.Script
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Thin Reduct EdgeCode Formula
open HeadClock.OldDef HeadClock.OldDef.Hist

variable {K : ℕ} {Z O : Type} {mem : Z → Z → Prop} {ρ : Z → O}
    {J : Lex (Keys K O) → Z → Prop} {σ : ℕ → Z} {τ : ℕ → O}

def sets (p : Form K) : ℕ → Form K
  | 0 => p
  | n+1 => .someSet n (sets p n)

theorem sets_eval (p : Form K) (n : ℕ) :
    (sets p n).eval mem ρ J σ τ ↔
      ∃ u : ℕ → Z, p.eval mem ρ J (fun i => if i < n then u i else σ i) τ := by
  induction n generalizing σ with
  | zero =>
    simp only [sets,Nat.not_lt_zero,if_false]
    exact ⟨fun t => ⟨σ,t⟩,fun ⟨_,t⟩ => t⟩
  | succ n ih =>
    simp only [sets,Form.eval,ih]
    have e (x : Z) (u : ℕ → Z) : (fun i => if i < n then u i else update σ n x i)
        = (fun i => if i < n+1 then update u n x i else σ i) := by
      funext i
      rcases lt_trichotomy i n with a|rfl|a
      · simp [a,a.ne,Nat.lt_succ_of_lt a]
      · simp
      simp [a.ne',Nat.not_lt.mpr a.le,show ¬i < n+1 by omega]
    simp only [e]
    exact ⟨fun ⟨x,u,h⟩ => ⟨_,h⟩,fun ⟨u,h⟩ => ⟨u n,u,by simpa using h⟩⟩

open SetTree.Build
def Timed (F : Body K) (q : Form (K+1)) :=
  ∀ {N O : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    {A : SetTree.Arithmetic W D} {B : Base} {j : Obj B → SetTree.Obj A}
    {ρ : SetTree.Obj A → O} {J : Lex (Keys (K+1) O) → SetTree.Obj A → Prop},
    Injective j → (∀ x y, SetTree.mem (j x) (j y) ↔ Mem (part B.V) x y) →
    (∀ x, L x ↔ ∃ y, j y = x) →
    Injective (fun p : At K B => ρ ∘ j ∘ mark B p) →
    ∀ (p : At K B) (z : Obj B),
    q.eval SetTree.mem ρ J (fun _ => j z) (addr (ρ ∘ j ∘ mark B p)) ↔
      F B p z (fun i y => J (toLex (ρ ∘ j ∘ mark B i)) (j y))

theorem timed {F : Body K} (a : Elementary F) : ∃ q, Timed F q := by
  obtain ⟨G,g⟩ := groundGuard (K+1)
  obtain ⟨p,e,b,v⟩ := a.code
  obtain ⟨f,w⟩ := compile (K:=K+1) p G e _ b
  obtain ⟨r,t⟩ := every (fun i : Fin (K+2) =>
    conj (G i.val (K+3)) (.atRank i.val i.val))
  refine ⟨sets (conj r f) (K+2),?_⟩
  intro N O W D A B j ρ J l m c u i z
  let τ := addr (ρ ∘ j ∘ mark B i)
  let push (v : ℕ → SetTree.Obj A) (s : ℕ) := if s < K+2 then v s else j z
  have gd : Restricts G SetTree.mem ρ J j :=
    fun i d L σ τ => (g _ _ L σ τ).trans (c _)
  have left (v : ℕ → SetTree.Obj A) :
      r.eval SetTree.mem ρ J (push v) τ ↔
        ∀ k : Fin (K+2), (∃ y, j y = v k.val) ∧ ρ (v k.val) = ρ (j (mark B i k)) := by
    refine t.trans (forall_congr' fun k => ?_)
    rw [conj_eval,gd _ _ (by omega),Form.eval]
    simp only [push,if_pos k.isLt,τ,addr,dif_pos k.isLt,comp_apply]
  have right (s : ℕ → SetTree.Obj A) (x : Fin (K+2) → Obj B)
      (h : ∀ k : Fin (K+2), j (x k) = s k.val) :
      f.eval SetTree.mem ρ J (push s) τ ↔ tagged F B (z,x) (pull j ρ J) := by
    refine Iff.trans (w l m gd ?_) (v B (z,x) _)
    intro n
    simp only [push,Hist.args]
    split
    · next hk => exact (h ⟨_,hk⟩).symm
    rfl
  rw [sets_eval]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨b,d⟩ := conj_eval.mp h
    have y := (left s).mp b
    choose x jx using fun k => (y k).1
    obtain ⟨p,rfl,k⟩ := (right s x jx).mp d
    have eq : p = i := by
      apply u
      funext q
      exact (congrArg ρ (jx q)).trans (y q).2
    subst p
    exact k
  intro h
  let s := addr (j ∘ mark B i)
  have jx (t : Fin (K+2)) : j (mark B i t) = s t.val := by
    simp only [s,addr,dif_pos t.isLt,comp_apply]
  exact ⟨s,conj_eval.mpr ⟨(left s).mpr (fun t =>
    ⟨⟨_,jx t⟩,congrArg ρ (jx t).symm⟩),(right s _ jx).mpr ⟨_,rfl,h⟩⟩⟩

#print axioms timed
end OmegaY.PTO.Gap.Aux.Script
