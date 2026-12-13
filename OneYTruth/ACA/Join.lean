import OneYTruth.ACA.Upper
import OneYTruth.ACA.GeoPairNames

/-! Packing three admitted sets into one parameter. The coding uses just
the two projection graphs, three distinct tags and a single instance of
arithmetic comprehension with the original three set parameters. -/
namespace OneY.PairPTO.ACA.Second
open Formula PairClause Function

variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}

private theorem three (h : Transfer standard W (fun _ => False)) :
    ∃ a b c : N, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  let f := Fml.ex 0 (.ex 1 (.ex 2 (.and (.neg (.eq 0 1))
    (.and (.neg (.eq 0 2)) (.neg (.eq 1 2))))))
  have t := h.truth f (by simp [f, Fml.Pure]) (by
    intro ρ
    simp only [f, Fml.Real, update_self, update_of_ne (by decide : (0 : Nat) ≠ 1),
      update_of_ne (by decide : (0 : Nat) ≠ 2), update_of_ne (by decide : (1 : Nat) ≠ 2)]
    exact ⟨0,1,2,by decide,by decide,by decide⟩) (fun _ => Classical.arbitrary N)
  simpa [f, Fml.Real] using t

private noncomputable def tagged (i X : Nat) : Formula :=
  .and (.rel leftIndex 0 i) (.ex 4 (.and (.rel rightIndex 0 4) (.mem 4 X)))

private def alt (p q : Formula) := Formula.neg (.and (.neg p) (.neg q))

private noncomputable def triple :=
  alt (tagged 1 0) (alt (tagged 2 1) (tagged 3 2))

omit [Nonempty N] in
private theorem real_alt (p q : Formula) (ρ : Nat → N) (η : Nat → N → Prop) :
    (alt p q).Real W D ρ η ↔ p.Real W D ρ η ∨ q.Real W D ρ η := by
  simp [alt, Real, or_iff_not_imp_left]

private theorem fiber (G : Transfer.PairGraph W leftIndex rightIndex)
    (P : N → Prop) (u : N) : Definable W P (fun i => P (G.pair u i)) :=
  (Definable.predicate W P).subst (G.def_pair.comp (DefFn.const W P u) (DefFn.id W P))

theorem join (h : Transfer standard W (fun _ => False))
    (base : ∀ p, Base numberTruth p → Valid W D p)
    {A B C : N → Prop} (a : D A) (b : D B) (c : D C) :
    ∃ P, D P ∧ Definable W P A ∧ Definable W P B ∧ Definable W P C := by
  obtain ⟨G⟩ := h.pairing standard_left standard_right
  obtain ⟨u,v,w,uv,uw,vw⟩ := three h
  have ar : triple.arith := by simp [triple, alt, tagged, arith]
  have fresh : ¬triple.free true 3 := by simp [triple, alt, tagged, free]
  let ρ := fun i : Nat => if i = 1 then u else if i = 2 then v else w
  let η := fun i : Nat => if i = 0 then A else if i = 1 then B else C
  have ad : ∀ i, D (η i) := by
    intro i
    unfold η
    split
    · exact a
    split
    · exact b
    · exact c
  have comp := base (comprehension 0 3 triple) (.comp ar fresh) ρ η ad
  obtain ⟨P,d,eq⟩ := comp
  rw [real_all] at eq
  have law (t i : N) : P (G.pair t i) ↔
      (t = u ∧ A i) ∨ (t = v ∧ B i) ∨ (t = w ∧ C i) := by
    have l := eq (G.pair t i)
    simp only [Real, real_imp, real_updateSet fresh, update_self] at l
    refine (Iff.intro l.1 l.2).trans ?_
    simp [triple, real_alt, tagged, Real, G.L, G.R, G.fst, G.snd, ρ, η]
  have ua : (fun i => P (G.pair u i)) = A := by
    funext i
    exact propext (by simpa [uv,uw] using law u i)
  have vb : (fun i => P (G.pair v i)) = B := by
    funext i
    exact propext (by simpa [uv.symm,vw] using law v i)
  have wc : (fun i => P (G.pair w i)) = C := by
    funext i
    exact propext (by simpa [uw.symm,vw.symm] using law w i)
  exact ⟨P,d,ua ▸ fiber G P u,vb ▸ fiber G P v,wc ▸ fiber G P w⟩

end OneY.PairPTO.ACA.Second
#print axioms OneY.PairPTO.ACA.Second.join
