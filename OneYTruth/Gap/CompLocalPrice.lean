import OneYTruth.Gap.CompStandard

/-! A later slot in a lower tuple is cheaper than *every* slot in
the current tuple. This applies to the continuation slot as well. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {v : Store K r m X}
  {i j : Fin r} {t a : Keys K X} {M : Mode K r X} {p q : F K r m}
  {d : Bool} {f g : X → X}

theorem lower_key (T : Setup K r m D X) {w : T.State} (h : Present w w.b t) (k : Present w w.b a)
    (lt : toLex t < toLex a) (j b c : ℕ) : T.dyn w j t b < T.dyn w j a c := by
  obtain ⟨x,e,l⟩ := lt
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨rfl,x,?_,?_⟩
  · intro y hy
    have ne : y ≠ Fin.last K := (hy.trans_le (Fin.le_last _)).ne
    simp only [dyn,Pi.toLex_apply,if_neg ne,show t y = a y from e y hy]
  change t x < a x at l
  simp only [dyn,Pi.toLex_apply,WithTop.coe_lt_coe]
  exact (w.across _ (h _).1 _ (k _).1 l _).trans_le
    ((w.first _ (k x).1).symm.trans_le ((w.inside _ (k x).1).monotone (Fin.zero_le _)))

theorem private_lt (T : Setup K r m D X) {w : T.State} (h : Present w w.b t)
    (ok : Ready w w.b v) (bound : p.shape.depth < n) (le : n ≤ D+1) (i : Fin r) (d) :
    T.charge w d (label (.localAt i t) v p) < T.dyn w (i.val+1) t (4*n) := by
  have sm (l : Tag K r m X) (e : (ofLex (T.charge w d l)).1 = 0) :
      T.charge w d l < T.dyn w (i.val+1) t (4*n) :=
    Prod.Lex.lt_iff.mpr (.inl (e.trans_lt (Nat.zero_lt_succ _)))
  have bit (s : Prop) : T.charge w d (Tag.bit s) < T.dyn w (i.val+1) t (4*n) := by
    unfold Tag.bit
    split <;> exact sm _ rfl
  have hd : tick d ≤ 1 := by cases d <;> decide
  cases p with
  | atom b =>
    cases b with
    | call j a e =>
      rw [label,evalAtom]
      split
      next b =>
        rcases b.2 with l | ⟨rfl,l⟩
        · exact Prod.Lex.lt_iff.mpr (.inl (Nat.succ_lt_succ l))
        exact T.lower_key (ok.key a) h l _ _ _
      exact sm _ rfl
    | bot | mem => exact sm _ rfl
    | _ => exact bit _
  | imp p q | all _ _ p =>
    apply T.dyn_lt _ _ _ h
    · simp only [F.shape,Prices.Form.depth] at bound
      omega
    unfold Prices.width
    omega

theorem local_cont {x : X} (s : T.Physical w x (label M v p)) (depth : p.shape.depth ≤ D) :
    T.charge w true (label M v p) < T.charge w false (label M v p) := by
  apply cont_lt s
  · intro l v' p' q' h
    right
    cases p with
    | imp => cases h; exact depth
    | all => contradiction
    | atom a =>
      cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
        first | contradiction | split at h <;> contradiction
  intro l v' a i p' h
  right
  cases p with
  | all => cases h; exact depth
  | imp => contradiction
  | atom a =>
    cases a <;> simp only [label,evalAtom,Tag.bit] at h <;>
      first | contradiction | split at h <;> contradiction

end OmegaY.PTO.Gap.Comp.Setup
