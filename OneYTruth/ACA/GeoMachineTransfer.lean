import OneYTruth.ACA.GeoTreeTransfer

/-! Transfer the interpretation of a one-step presentation. Only three
extra arithmetic laws concern the states, compared to GeoTreeTransfer. -/
namespace OneY.PairPTO.ACA.Transfer
open Fml Geo

variable {N : Type} [Nonempty N] [LinearOrder N] [Zero N]
  {W : Nat → N → N → Prop} {P : N → Prop} {V : Nat → Nat → Nat → Prop}
  (h : Transfer V W P) {o : Nat}
  {lt source step : Nat} (A : Machine Nat) (D : DefArithmetic W P)

include h

theorem machine (a : V o = fun x y => x < y) (b : W o = (· < ·))
    (l : V lt = A.lt) (u : V source = fun x y => A.start x = y) (v : V step = A.step)
    (r : Primrec A.root) (s : PrimrecRel A.sub) (c : PrimrecRel A.child)
    (d : Primrec A.digit) (st : Primrec A.state) :
    ∃ B : Machine N, Internal D.model B ∧ B.lt = W lt ∧
      W source = (fun x y => B.start x = y) ∧ B.step = W step := by
  obtain ⟨rt,root,r₁,r₂,dr⟩ := h.unary r
  obtain ⟨dt,digit,d₁,d₂,dd⟩ := h.unary d
  obtain ⟨state,t,t₁,t₂,ds⟩ := h.unary st
  obtain ⟨sub,e⟩ := h.pr (r := A.sub) s
  obtain ⟨ch,f⟩ := h.pr (r := A.child) c
  obtain ⟨B,eqL,eqS,eqC,eqR,eqD⟩ := h.tree A.toTree a b l e f r₁ r₂ d₁ d₂
  obtain ⟨initial,g⟩ := h.function u
  let α := fun _ : Nat => Classical.arbitrary N
  have init := h.truth (all' 0 (all' 1 (all' 2 (arr ((rel rt 0 1).and (rel state 1 2))
    (rel source 0 2))))) (by simp [all',arr,Fml.Pure]) (by
      simp [real_all,real_arr,Real,r₁,t₁,u,A.begin_at]) α
  have sound := h.truth (all' 0 (all' 1 (all' 2 (all' 3 (arr (rel ch 0 1)
    (arr (rel state 0 2) (arr (rel state 1 3) (rel step 2 3))))))))
    (by simp [all',arr,Fml.Pure]) (by
      simp [real_all,real_arr,Real,f,t₁,v]
      exact fun _ _ => A.sound) α
  have complete := h.truth (all' 0 (all' 1 (all' 2 (arr (rel state 0 1)
    (arr (rel step 1 2) (.ex 3 ((rel ch 0 3).and (rel state 3 2))))))))
    (by simp [all',arr,Fml.Pure]) (by
      simp [real_all,real_arr,Real,t₁,v,f]
      rintro i _ z rfl
      exact A.complete i z) α
  simp [real_all,real_arr,Real,r₂,t₂,g] at init
  simp [real_all,real_arr,Real,t₂] at sound complete
  have first (n : N) : t (B.root n) = initial n := by
    rw [eqR]
    exact (init n).symm
  have one {p q : N} (h : B.child p q) : W step (t p) (t q) :=
    sound p q (eqC ▸ h)
  have grow (p z : N) (h : W step (t p) z) : ∃ q, B.child p q ∧ t q = z := by
    rw [eqC]
    exact complete _ _ _ rfl h
  let C : Machine N := ⟨B,initial,W step,t,first,one,grow⟩
  refine ⟨C,?_,eqL,g,rfl⟩
  have ih : Internal D.model C := by
    refine ⟨?_,?_,?_,?_,?_,ds⟩
    · change DefFn W P B.root
      rw [eqR]
      exact dr
    · change Bin D.model B.sub
      rw [eqS]
      exact D.bin (Definable₂.rel W P _)
    · change Bin D.model B.child
      rw [eqC]
      exact D.bin (Definable₂.rel W P _)
    · change DefFn W P B.digit
      rw [eqD]
      exact dd
    · change Bin D.model B.lt
      rw [eqL]
      exact D.bin (Definable₂.rel W P _)
  exact ih

end OneY.PairPTO.ACA.Transfer
#print axioms OneY.PairPTO.ACA.Transfer.machine
