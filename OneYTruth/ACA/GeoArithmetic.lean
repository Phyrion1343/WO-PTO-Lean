import OneYTruth.ACA.GeoSequence

/-!
# Constructing a Henkin arithmetic from the transferred vocabulary

The choice of the order symbol is arbitrary subject to its standard
extension being strict natural order. The hypothesis on induction is
exactly transfinite induction on this symbol for first-order formulas
allowing the distinguished predicate.
-/
namespace OneY.PairPTO.ACA.Transfer
open Fml PairGraph
open scoped Classical

variable {N : Type} [Nonempty N]
  {W : Nat → N → N → Prop} {P : N → Prop} {V : Nat → Nat → Nat → Prop}
  (h : Transfer V W P) {o : Nat}

include h

theorem zero (a : V o = fun x y => x < y) :
    ∃ z, ∀ j, ¬ W o j z := by
  have r := h.truth (.ex 0 (all' 1 (rel o 1 0).neg)) (by simp [all',Fml.Pure])
    (by simp [real_all,Real,a]; exact ⟨0,Nat.zero_le⟩) (fun _ => Classical.arbitrary N)
  simpa [real_all,Real] using r

theorem successor (a : V o = fun x y => x < y) {u : Nat} (e : V u = fun x y => x+1 = y)
    {S : N → N} (b : W u = fun x y => S x = y) :
    ∀ i j, ¬W o j (S i) ↔ W o i j := by
  have r := h.truth (all' 0 (all' 1 (all' 2
    (arr (rel u 0 2) (iff' (rel o 1 2).neg (rel o 0 1))))))
    (by simp [all',arr,iff',Fml.Pure]) (by
      simp [real_all,real_arr,real_iff,Real,a,e]) (fun _ => Classical.arbitrary N)
  simpa [real_all,real_arr,real_iff,Real,b] using r

private theorem parts [LinearOrder N] [Zero N]
    (a : V o = fun x y => x < y) (order_eq : W o = (· < ·))
    (z : ∀ j : N, 0 ≤ j)
    (ti : ∀ p, Definable W P p → (∀ i, (∀ j, j < i → p j) → p i) → ∀ i, p i) :
    Nonempty (DefArithmetic W P) := by
  obtain ⟨u,S,e,b,ds⟩ := h.unary Primrec.succ
  have sc := h.successor a e b
  rw [order_eq] at sc
  have next (i j : N) : S i ≤ j ↔ i < j := (not_lt (a := j) (b := S i)).symm.trans (sc i j)
  have less : Definable₂ W P (· < ·) := order_eq ▸ Definable₂.rel W P o
  have le : Definable₂ W P (· ≤ ·) :=
    fun i j => (less j i).neg.of_eq (fun _ => not_lt)
  obtain ⟨l,hl⟩ := h.name (Primrec.fst.comp Primrec.unpair)
  obtain ⟨r,hr⟩ := h.name (Primrec.snd.comp Primrec.unpair)
  obtain ⟨G⟩ := h.pairing hl hr
  obtain ⟨v,t,et,bt,dt⟩ := h.unary fetch_pr
  have dl := Definable₂.rel W P l
  have dr := Definable₂.rel W P r
  rw [G.L] at dl
  rw [G.R] at dr
  have app := h.append a hl hr et G bt
  rw [order_eq] at app
  have pred : ∀ i, i = 0 ∨ ∃ j, S j = i := by
    intro i
    by_cases eq : i = 0
    · exact .inl eq
    have exists_pred := h.truth (all' 0 (alt (all' 1 (rel o 1 0).neg) (.ex 1 (rel u 1 0))))
      (by simp [all',alt,Fml.Pure]) (by
        simp [real_all,real_alt,Real,a,e]
        intro i
        cases i <;> simp) (fun _ => Classical.arbitrary N)
    simp [real_all,real_alt,Real,order_eq,b] at exists_pred
    exact .inr ((exists_pred i).resolve_left (fun k => eq (le_antisymm (k 0) (z _))))
  refine ⟨S,z,next,?_,ds,le,G.pair,G.left,G.right,G.def_pair,dl,dr,G.fst,G.snd,
    fun i j => t (G.pair i j),G.def_app dt,app⟩
  intro p hp init step
  apply ti p hp
  intro i ih
  rcases pred i with rfl | ⟨j,rfl⟩
  · exact init
  · exact step j (ih j ((next j _).mp le_rfl))

theorem arithmetic (a : V o = fun x y => x < y)
    (ti : ∀ p, Definable W P p → (∀ i, (∀ j, W o j i → p j) → p i) → ∀ i, p i) :
    ∃ (_ : LinearOrder N) (_ : Zero N), W o = (· < ·) ∧ Nonempty (DefArithmetic W P) := by
  letI := h.order a
  letI := linearOrderOfSTO (W o)
  obtain ⟨z,hz⟩ := h.zero a
  letI : Zero N := ⟨z⟩
  exact ⟨inferInstance,inferInstance,rfl,h.parts a rfl (fun j => le_of_not_gt (hz j)) ti⟩

end OneY.PairPTO.ACA.Transfer
#print axioms OneY.PairPTO.ACA.Transfer.arithmetic
