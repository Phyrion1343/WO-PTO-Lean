import OneYTruth.Gap.GOneReadReal

/-!
An internally bounded list of labels from the enumerated initial segment
can be coded by one natural number whenever its entries are given by a
bounded graph. In particular this also applies to nonstandard list lengths.
-/
namespace OmegaY.PTO.Gap.Thin.GOneRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : InternalHull.Rel 2 1 (Axis H)} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}


theorem all_num {P : X → Num V → Prop} (H : HeadData V)
    (f : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map Θ Γ π →
      ∀ y : Z → Num V, Term Θ (fun z => (y z).val) → Def V Θ (fun z => P (π z) (y z))) :
    Def V Γ (fun x => ∀ y, P x y) :=
  (f Prod.fst (Map.fst Γ nat) Prod.snd (Term.snd _ _)).all (BoundedDef.numbers H)

abbrev labels (A : Raw (Tests V)) (e : Num V ≃ Set.Iic E) (v i : Num V) :=
  (e (Digit A v i)).val

theorem label_point {v i : X → Num V} (D : PairGraph.Defines H (Digit A))
    (hi : E < a H) (list : Lists H g.val e) (p : Calc H Γ v) (q : Calc H Γ i) :
    Point H Γ (fun x => labels A e (v x) (i x)) :=
  point hi list (Eval.op D p q)

theorem labels_inj {x y : Num V} (h : (e x).val = (e y).val) : x = y :=
  e.injective (Subtype.ext h)

def Initial (A : Raw (Tests V)) (e : Num V ≃ Set.Iic E)
    (f : Num V → Axis H) (n : Num V) :=
  letI := numOrder H
  ∃ w, ∀ i, i < n → labels A e w i = f i

theorem initial_real (D : PairGraph.Defines H (Digit A)) (hi : E < a H)
    (list : Lists H g.val e) {f : Num V → Axis H} (p : Point H {nat} f) :
    Reals V (Initial A e f) := by
  letI := numOrder H
  have d : Def V {nat} (Initial A e f) := by
    refine Def.existsNum H ?_
    intro Y Δ π s w t
    refine all_num H ?_
    intro Z Θ ρ m i a
    have inc : Map Θ {nat} i := by
      rintro _ rfl
      exact a
    have num : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
    have k := Eval.number H a
    exact (Eval.num_lt k ((s.trans m).num num)).imp
      (Eval.axis_eq (label_point D hi list (m.num (Eval.number H t)) k) (inc.point p))
  exact d.reals H

theorem to_code (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (D : PairGraph.Defines H (Digit A)) (hi : E < a H) (list : Lists H g.val e)
    {f : Num V → Axis H} (p : Point H {nat} f) (bd : ∀ i, f i ≤ E)
    (n : Num V) : Initial A e f n := by
  letI := numOrder H
  refine F.induction _ (initial_real D hi list p) ?_ n
  intro j prev
  rcases h.pred j with rfl|⟨t,rfl⟩
  · exact ⟨A.zero,fun i l => (h.zero i ((h.agree _ _).mpr l)).elim⟩
  obtain ⟨w,v⟩ := prev t ((h.agree _ _).mpr (h.step _))
  obtain ⟨x,b⟩ := e.surjective ⟨f t,bd t⟩
  obtain ⟨u,m,old⟩ := A.append w t x
  refine ⟨u,fun i l => ?_⟩
  rcases ((h.lt_succ t i).mp l).lt_or_eq with lt|rfl
  · rw [labels,Digit,old _ ((h.agree _ _).mpr lt)]
    exact v i lt
  rw [labels,Digit,m,b]

noncomputable def arith (H : HeadData V) := BareNumbers.arithmetic H (BareNumbers.numbers H)

noncomputable def shift (H : HeadData V) := (arith H).plus

theorem strict (H : HeadData V) (w : Num V) :
    letI := numOrder H; StrictMono (shift H w) :=
  letI := numOrder H; BarePair.add_strict (num_lt H) (arith H) w

theorem lower (H : HeadData V) (w i : Num V) :
    letI := numOrder H; w ≤ shift H w i :=
  letI := numOrder H; BarePair.add_le (num_lt H) (arith H) w i

noncomputable def down (H : HeadData V) (w i : Num V) :=
  letI := numOrder H
  if h : w ≤ i then (BarePair.add_exists (num_lt H) (arith H) w i h).choose
  else (BareNumbers.numbers H).zero

theorem down_equation {w i : Num V} (l : letI := numOrder H; w ≤ i) :
    shift H w (down H w i) = i := by
  letI := numOrder H
  rw [down,dif_pos l]
  exact (BarePair.add_exists (num_lt H) (arith H) w i l).choose_spec

theorem left_inv (H : HeadData V) (w i : Num V) : down H w (shift H w i) = i :=
  letI := numOrder H; (strict H w).injective (down_equation (lower H w i))

theorem down_point (H : HeadData V) (w : Num V) : Calc H {nat} (down H w) := by
  letI := numOrder H
  have x : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  have i := Map.fst {nat (V:=V)} (nat (V:=V))
  have u := i.num x
  have v := Eval.number H (Term.snd {nat (V:=V)} (nat (V:=V)))
  have l := Eval.num_lt u (Eval.constant H w)
  have k := Eval.num_eq (Eval.op (arith H).addDef (Eval.constant H w) v) u
  have m := Eval.num_eq (Eval.constant H (BareNumbers.numbers H).zero) v
  apply ((l.neg.and k).or (l.and m)).congr
  rintro ⟨a,b⟩
  change (¬ a < w) ∧ shift H w b = a ∨ a < w ∧ (BareNumbers.numbers H).zero = b ↔ _
  rcases lt_or_ge a w with z|z
  · simp [z,down,z.not_ge]
  simp only [z.not_gt, not_false_eq_true, true_and, false_and, or_false]
  exact ⟨fun t => (strict H w).injective ((down_equation z).trans t.symm),
    fun t => t ▸ down_equation z⟩

#print axioms to_code
#print axioms down_point
end OmegaY.PTO.Gap.Thin.GOneRead
