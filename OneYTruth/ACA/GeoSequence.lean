import OneYTruth.ACA.GeoPairing
import OneYTruth.PairPTO.PairIdeal

/-! Transfer of one-step extension of a sequence code. The single
standard computation uses the same serialization as the sparse game. -/
namespace OneY.PairPTO.ACA.Transfer
open Fml PairGraph Sparse.Least

def fetch (z : Nat) := entry z.unpair.1 z.unpair.2

theorem fetch_pr : Primrec fetch :=
  entry_pr.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

theorem fetch_pair (i j) : fetch (Nat.pair i j) = entry i j := by simp [fetch]

private theorem extend_nat (c n x : Nat) :
    ∃ d, entry d n = x ∧ ∀ i, i < n → entry d i = entry c i := by
  let f := fun i => if i = n then x else entry c i
  refine ⟨pack f (n+1),?_,fun i hi => ?_⟩
  · rw [entry_pack f (Nat.lt_succ_self _)]
    simp [f]
  · rw [entry_pack f (Nat.lt_succ_of_lt hi)]
    exact if_neg hi.ne

private def extendF (l r u o : Nat) : Fml :=
  all' 0 (all' 1 (all' 2 (.ex 3 ((app l r u 3 1 2 6).and (all' 4
    (arr (rel o 4 1) (.ex 5 ((app l r u 3 4 5 6).and (app l r u 0 4 5 6)))))))))

variable {N : Type} {W : Nat → N → N → Prop} {P : N → Prop} {V : Nat → Nat → Nat → Prop}
variable {l r u o : Nat} {f : N → N}

private theorem real_extend (G : PairGraph W l r)
    (d : W u = fun x y => f x = y) (σ : Nat → N) :
    (extendF l r u o).Real W P σ ↔ ∀ c n x, ∃ z,
      f (G.pair z n) = x ∧ ∀ i, W o i n → f (G.pair c i) = f (G.pair z i) := by
  simp only [extendF,real_all,real_arr,Real,
    G.real_app d 3 1 2 6 (by decide) (by decide) (by decide),
    G.real_app d 3 4 5 6 (by decide) (by decide) (by decide),
    G.real_app d 0 4 5 6 (by decide) (by decide) (by decide)]
  simp

variable [Nonempty N] (h : Transfer V W P)
include h

theorem append (a : V o = fun i j => i < j) (e : V l = fun x y => x.unpair.1 = y)
    (b : V r = fun x y => x.unpair.2 = y) (g : V u = fun x y => fetch x = y)
    (G : PairGraph W l r) (d : W u = fun x y => f x = y) :
    ∀ c n x, ∃ z, f (G.pair z n) = x ∧ ∀ i, W o i n → f (G.pair z i) = f (G.pair c i) := by
  have t := h.truth (extendF l r u o)
    (by simp [extendF,all',arr,app,Fml.Pure]) (by
      intro ρ
      rw [real_extend (nat e b) g,a]
      simp only [nat,fetch_pair]
      intro c n x
      obtain ⟨v,w,r⟩ := extend_nat c n x
      exact ⟨v,w,fun i l => (r i l).symm⟩) (fun _ => Classical.arbitrary N)
  rw [real_extend G d] at t
  intro c n x
  obtain ⟨v,w,r⟩ := t c n x
  exact ⟨v,w,fun i l => (r i l).symm⟩

end OneY.PairPTO.ACA.Transfer
