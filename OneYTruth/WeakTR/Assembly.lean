import OneYTruth.WeakTR.Install

/-! Induction on the number of remaining declarations. Installed entries retain their own names. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {w : Entry} {es : List Entry}
def Staged (d : Supply s a H p n) (w : Entry) :=
  ∀ N b, 0 < b → b ≤ N → Usable (expand s N) w (d.root b)

theorem staged (d : Supply s a H p n) (h : Usable s w a) : Staged d w := by
  intro N b l r
  have v := d.span l r
  rw [d.root_zero] at v
  exact h.advance (frozen s _) d.lt v

theorem setup (spare : ℕ) (d : Supply s a H p n)
    (q : ∀ w ∈ es, Staged d w)
    (sep : es.Pairwise (fun u v => u.d < v.z))
    (old : ∀ w ∈ es, w.d < last s) :
    ∃ (u : ZeroY.Expr) (L : List Entry) (A K P : ℕ) (g : Supply u A K P 0),
      ExpansionPath s u ∧ L.length = es.length+n ∧
      L.Pairwise (fun w v => w.d < v.z) ∧ (∀ w ∈ L, Staged g w) ∧
      (∀ w ∈ L, w.d < last u) ∧ H ≤ K := by
  induction n generalizing es s a H p with
  | zero => exact ⟨s,es,a,H,p,d,.refl _,rfl,sep,q,old,le_rfl⟩
  | succ n ih =>
    obtain ⟨v,e,K,path,k,l,main,_,end',back,g,h⟩ := install d spare
    have active (w) (m : w ∈ es ++ [e]) : Staged g w := by
      rcases List.mem_append.mp m with m|m
      · exact staged g (back w (q w m))
      obtain rfl := List.mem_singleton.mp m
      exact h
    have next : (es ++ [e]).Pairwise (fun w v => w.d < v.z) := by
      refine List.pairwise_append.mpr ⟨sep,by simp,?_⟩
      intro w m v h
      obtain rfl := List.mem_singleton.mp h
      exact (old _ m).trans_le l
    have stop (w) (m : w ∈ es ++ [e]) : w.d < last v := by
      rcases List.mem_append.mp m with m|m
      · exact (back w (q w m)).later.trans g.lt
      obtain rfl := List.mem_singleton.mp m
      omega
    obtain ⟨u,L,A,J,P,f,b,len,c,t,z,hK⟩ := ih g active next stop
    have step : H < K := by
      have r : ht v a = H := (k.height d.lt).symm.trans d.base
      exact r.symm.trans_lt ((full_lt main).trans_eq g.base)
    refine ⟨u,L,A,J,P,f,path.trans b,?_,c,t,z,step.le.trans hK⟩
    rw [len,List.length_append,List.length_singleton]
    omega

theorem finite_layout (n spare : ℕ) :
    ∃ (u : ZeroY.Expr) (L : List Entry) (A K P : ℕ) (g : Supply u A K P 0),
      ExpansionPath (F n) u ∧ L.length = n ∧
      L.Pairwise (fun w v => w.d < v.z) ∧ (∀ w ∈ L, Staged g w) ∧
      (∀ w ∈ L, w.d < last u) ∧ 2 ≤ K := by
  obtain ⟨s,path,d⟩ := prepare n
  obtain ⟨u,L,A,K,P,g,b,len,c,t,z,hK⟩ := setup (es:=[]) spare d.supply
    (by simp) (by simp) (by simp)
  exact ⟨u,L,A,K,P,g,path.trans b,by simpa using len,c,t,z,hK⟩

#print axioms finite_layout

end Seed

end OneY.WeakTR
