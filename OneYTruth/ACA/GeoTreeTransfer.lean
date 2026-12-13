import OneYTruth.ACA.GeoArithmetic
import OneYTruth.ACA.GeoTree

/-! Transfer finite tree laws using only binary graph atoms. -/
namespace OneY.PairPTO.ACA.Transfer
open Fml Geo

variable {N : Type} [Nonempty N] [LinearOrder N]
  {W : Nat → N → N → Prop} {P : N → Prop} {V : Nat → Nat → Nat → Prop}
  (h : Transfer V W P) {o : Nat}
  {lt sub ch rt dt : Nat} (A : Tree Nat)
  {root digit : N → N}

include h

theorem tree (a : V o = fun x y => x < y) (b : W o = (· < ·))
    (l : V lt = A.lt) (s : V sub = A.sub) (c : V ch = A.child)
    (r : V rt = fun x y => A.root x = y) (r' : W rt = fun x y => root x = y)
    (d : V dt = fun x y => A.digit x = y) (d' : W dt = fun x y => digit x = y) :
    ∃ B : Tree N, B.lt = W lt ∧ B.sub = W sub ∧ B.child = W ch ∧
      B.root = root ∧ B.digit = digit := by
  let α := fun _ : Nat => Classical.arbitrary N
  have irr := h.truth (all' 0 (rel lt 0 0).neg) (by simp [all',Fml.Pure])
    (by simp [real_all,Real,l,A.irrefl]) α
  have tr := h.truth (all' 0 (all' 1 (all' 2 (arr ((rel lt 0 1).and (rel lt 1 2)) (rel lt 0 2)))))
    (by simp [all',arr,Fml.Pure]) (by
      simp [real_all,real_arr,Real,l]
      exact fun _ _ _ => A.trans) α
  have cover := h.truth (all' 0 (.ex 1 (.ex 2 ((rel rt 1 2).and (rel sub 2 0)))))
    (by simp [all',Fml.Pure]) (by
      simp [real_all,Real,r,s]
      exact A.cover) α
  have roots := h.truth (all' 0 (all' 1 (all' 2 (arr ((rel rt 0 2).and (rel lt 1 2))
    (alt (rel sub 2 1) (.ex 3 ((rel o 3 0).and (.ex 4 ((rel rt 3 4).and (rel sub 4 1))))))))))
    (by simp [all',arr,alt,Fml.Pure]) (by
      simp [real_all,real_arr,real_alt,Real,r,l,s,a]
      exact fun _ _ => A.roots) α
  have split := h.truth (all' 0 (all' 1 (arr (rel sub 0 1)
    (alt (.eq 1 0) (.ex 2 ((rel ch 0 2).and (rel sub 2 1)))))))
    (by simp [all',arr,alt,Fml.Pure]) (by
      simp [real_all,real_arr,real_alt,Real,s,c]
      exact fun _ _ => A.split) α
  have before := h.truth (all' 0 (all' 1 (arr (rel ch 0 1) (rel lt 1 0))))
    (by simp [all',arr,Fml.Pure]) (by
      simp [real_all,real_arr,Real,c,l]
      exact fun _ _ => A.before) α
  let low := Fml.ex 4 ((rel dt 3 4).and (.ex 5 ((rel dt 1 5).and (rel o 4 5))))
  have siblings := h.truth (all' 0 (all' 1 (all' 2 (arr (rel ch 0 1)
    (arr (rel sub 0 2) (arr (rel lt 2 1)
      (alt (rel sub 1 2) (.ex 3 ((rel ch 0 3).and (low.and (rel sub 3 2)))))))))))
    (by simp [low,all',arr,alt,Fml.Pure]) (by
      simp [low,real_all,real_arr,real_alt,Real,c,l,s,d,a]
      exact fun _ _ _ => A.siblings) α
  simp [real_all,real_arr,real_alt,Real] at irr tr split before
  simp [real_all,real_arr,real_alt,Real,r',b] at roots
  simp [real_all,Real,r'] at cover
  simp [low,real_all,real_arr,real_alt,Real,d',b] at siblings
  exact ⟨⟨root,W sub,W ch,digit,W lt,irr,fun {_ _ _} => tr _ _ _,cover,
    fun {_ _} => roots _ _,fun {_ _} => split _ _,fun {_ _} => before _ _,
    fun {_ _ _} => siblings _ _ _⟩,rfl,rfl,rfl,rfl,rfl⟩

end OneY.PairPTO.ACA.Transfer
#print axioms OneY.PairPTO.ACA.Transfer.tree
