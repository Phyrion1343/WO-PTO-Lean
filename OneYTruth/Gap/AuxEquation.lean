import OneYTruth.Gap.AuxCompile

/-! The recursive signature for any fixed formula of the expanded set
language. The one actual parameter consists of a pointed graph and
a filler ordinal. Neither depends on the length of the recursion. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

namespace Script
open SetTree (Obj Point elem Edge Link Diagram Bisim Same)
variable {B : Frame K 2 (m+1) N R O} {A : SetTree.Arithmetic B.test B.sets}
  {v : Val N R O}


def addr (t : Keys K O) (i : ℕ) := if h : i < K+1 then t ⟨i,h⟩ else t 0

def swapSlots (K : ℕ) : Names :=
  ⟨fun _ => 0,fun _ => 0,fun i => if i = 0 then K+1 else addr (keys K) (i-1)⟩

def body (f : Form K) : F K 2 1 := f.run.rename (swapSlots K)
def laws (f : Form K) := Joint.signature (body f)

variable {C : Frame K 2 1 N R O} {D : SetTree.Arithmetic C.test C.sets}
  [LinearOrder O] {f : Form K} (h : Good C (laws f))

theorem first (f : Form K) : (laws f).body 0 = Ranking.body K 1 0 := rfl

omit [LinearOrder O] in
theorem slots (t : Keys K O) (a : Args 1 N R O) :
    let w := (a.put t).subst (swapSlots K)
    w.ord 0 = a.ord 0 ∧ tail w = addr t := by
  refine ⟨?_,?_⟩
  · simp [Val.subst,swapSlots,Args.put]
  funext i
  by_cases e : i < K+1
  · simp only [tail,Val.subst,comp_apply,swapSlots,Nat.succ_ne_zero,if_false,
      Nat.add_sub_cancel,addr,dif_pos e,keys,Args.put]
  simp [tail,Val.subst,swapSlots,addr,show ¬i ≤ K by omega,keys,Args.put]

include h
theorem eval (t : Keys K O) {z : Obj D} {a : Args 1 N R O} {d : O}
    (n : Joint.Encodes z a d) :
    (C.mask 1 t).holds (a.put t) (body f) ↔
      f.eval SetTree.mem (Ranking.rank h (first f) d)
        (Joint.row (C.mask 1 t) d) (fun _ => z) (addr t) := by
  obtain ⟨q,rfl,n,u,j,b⟩ := n
  have e : corr C ((a.put t).subst (swapSlots K)) (fun _ => elem q) := by
    intro i
    exact ⟨q,⟨b,(congrFun n 0).symm⟩,rfl⟩
  have g := slots t a
  rw [body,F.rename_spec]
  refine (correct (p:=body f) h t f e).trans ?_
  erw [g.1,g.2,j]
  rfl

theorem equation (t : Lex (Keys K O)) (z : Obj D) (d : O) :
    Joint.row C d t z ↔ Monotone (ofLex t) ∧
      f.eval SetTree.mem (Ranking.rank h (first f) d)
        (Uniform.prev (Joint.row C d) t) (fun _ => z) (addr (ofLex t)) := by
  have prev : Joint.row (C.mask 1 (ofLex t)) (A:=D) d =
      Uniform.prev (Joint.row C d) t :=
    funext fun i => funext fun x => propext (Joint.prior (p:=body f) h i t x d)
  erw [← prev,← Joint.legal (p:=body f) h]
  have read (a : Args 1 N R O) (c : Joint.Encodes z a d) :=
    (Joint.equation (p:=body f) h (ofLex t) a).trans (and_congr Iff.rfl (eval h _ c))
  constructor
  · rintro ⟨a,c,b⟩
    exact (read a c).mp b
  intro y
  obtain ⟨a,c⟩ := Joint.code (m:=0) z d
  exact ⟨a,c,(read a c).mpr y⟩

#print axioms equation
end Script
end OmegaY.PTO.Gap.Aux
