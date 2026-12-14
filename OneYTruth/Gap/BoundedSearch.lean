import OneYTruth.Gap.BoundedRequest
import OneYTruth.Gap.HullStages

/-!
# Definability of the two kinds of hull demands

The enumerating graph, the bound and the numerical list codes are all
variable. A key digit decoded from zero is the top marker, and a
successor digit is evaluated through the enumeration at its predecessor.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

open HullClosure Enumeration
variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (rep : RowMatrix.Represents H A T R)
    {u v : X → Axis H} {g : X → Old V} {e : ∀ x, Num V ≃ Set.Iic (u x)}
    {n d m c q i : X → Num V}

theorem Eval.read (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (ti : Calc H Γ i) :
    Point H Γ (fun x => (e x (i x)).val) := by
  let m := Map.fst Γ (Axis.val (M := H))
  have b := Term.snd Γ (Axis.val (M := H))
  have test := Eval.useNum (m.num ti) (Def.entry ((m.term tg).fst nat) (Term.snd _ nat) (b.fst nat))
  apply ((Def.mem b (Term.const H.height)).and test).congr
  rintro ⟨x,y⟩
  exact ⟨fun ⟨l,z⟩ => (list _ _ _ l).mp z,fun z => by
    have l := (e x (i x)).property.trans_lt (hi x)
    have a : y < Canonical.a H := lt_of_eq_of_lt z.symm l
    exact ⟨a,(list _ _ _ a).mpr z⟩⟩

include h in
theorem Eval.succNum (p : Calc H Γ i) : Calc H Γ (fun x => A.S (i x)) := by
  letI := numOrder H
  let m := Map.fst Γ (nat (V := V))
  let y := Eval.number H (Term.snd Γ (nat (V := V)))
  have all := Def.existsNum (V := V) (Γ := up Γ (nat (V := V))) H
    (S := fun z t => t < z.2 ∧ i z.1 < t) (by
      intro Z Θ π z t l
      exact (Eval.num_lt (Eval.number H l) (z.num y)).and
        (Eval.num_lt (z.num (m.num p)) (Eval.number H l)))
  apply ((Eval.num_lt (m.num p) y).and all.neg).congr
  rintro ⟨x,b⟩
  change (i x < b ∧ ¬∃ t, t < b ∧ i x < t) ↔ A.S (i x) = b
  constructor
  · rintro ⟨a,n⟩
    exact le_antisymm (le_of_not_gt (fun e => a.not_ge ((h.lt_succ _ _).mp e)))
      (le_of_not_gt (fun e => n ⟨_,e,h.step _⟩))
  rintro rfl
  exact ⟨h.step _,fun ⟨_,t,z⟩ => z.not_ge ((h.lt_succ _ _).mp t)⟩

theorem Eval.coord (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (ti : Calc H Γ i) :
    letI := numOrder H
    Point H Γ (fun x => place H (h.coord (e x) (i x))) := by
  letI := numOrder H
  let m := Map.fst Γ (Axis.val (M := H))
  let y := Eval.axis (Term.snd Γ (Axis.val (M := H)))
  have z := (Eval.num_eq (m.num ti) (Eval.constant H A.zero)).and
    (Eval.axis_eq (Eval.constAxis (a H)) y)
  have p := Def.existsNum H (Γ := up Γ (Axis.val (M := H)))
    (S := fun z t => A.S t = i z.1 ∧ (e z.1 t).val = z.2) (by
      intro Z Θ π w t l
      exact (Eval.num_eq (Eval.succNum h (Eval.number H l)) (w.num (m.num ti))).and
        (Eval.axis_eq (Eval.read (fun _ => hi _) (fun _ => list _)
          (w.term (m.term tg)) (Eval.number H l)) (w.point y)))
  apply (z.or p).congr
  rintro ⟨x,b⟩
  change ((i x = A.zero ∧ a H = b) ∨ (∃ t, A.S t = i x ∧ (e x t).val = b)) ↔
    place H (h.coord (e x) (i x)) = b
  constructor
  · rintro (⟨a,v⟩|⟨t,a,v⟩)
    · rw [a,h.coord_zero]; exact v
    rw [← a,h.coord_succ]; exact v
  rcases h.pred (i x) with a|⟨t,a⟩
  · rw [a,h.coord_zero]; exact fun v => .inl ⟨rfl,v⟩
  rw [← a,h.coord_succ]; exact fun v => .inr ⟨t,rfl,v⟩

include D in
theorem KeyVar.of_code (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (tq : Term Γ (fun x => (q x).val)) :
    KeyVar H Γ (fun x => key (k := k) h (e x) (q x)) := by
  letI := numOrder H
  constructor
  · intro x i
    change RowMatrix.ValidDigit H (h.coord (e x) (Digit A (q x) (Sentence.num A i.val)))
    rcases h.pred (Digit A (q x) (Sentence.num A i.val)) with a|⟨t,a⟩
    · rw [a,h.coord_zero]; exact fun _ e => (WithTop.coe_ne_top e.symm).elim
    rw [← a,h.coord_succ]
    exact fun z l => WithTop.coe_injective l ▸ (e x t).property.trans_lt (hi x)
  exact fun i => Eval.coord h hi list tg (Eval.op D (Eval.number H tq) (Eval.constant H _))

namespace Def
include P D rep

theorem hasPos (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (tn : Term Γ (fun x => (n x).val))
    (td : Term Γ (fun x => (d x).val)) (tm : Term Γ (fun x => (m x).val))
    (tc : Term Γ (fun x => (c x).val)) (tv : Term Γ (fun x => (v x).val)) :
    letI := numOrder H
    Def V Γ (fun x => ∃ f, Low f (v x) ∧ Pos A R (e x) (n x) (d x) (m x) (c x) f) := by
  letI := numOrder H
  have test : Def V Γ (fun x => ∃ f, Coded H (n x) f ∧ Low f (v x) ∧
      Pos A R (e x) (n x) (d x) (m x) (c x) f) := by
    refine some_tuple (num_lt H) tn ?_
    intro Y Θ π z g' f t
    refine (low (num_lt H) t (Eval.axis (z.term tv))).and
      ((holds (num_lt H) P D rep t (z.term td) (Eval.constAxis (a H))).and ?_)
    refine ix (num_lt H) t.width H ?_
    intro Z Λ ρ l i j
    let b := z.trans l
    have digit := Eval.op D (Eval.number H (b.term tc)) (Eval.number H j)
    exact (Eval.num_lt (Eval.number H j) (Eval.number H (b.term tm))).imp
      (Eval.axis_eq ((t.comp l).atIndex (u := i) j)
        (Eval.read (fun _ => hi _) (fun _ => list _) (b.term tg) digit))
  exact test.congr fun x => exists_congr fun f =>
    ⟨fun h => h.2,fun h => ⟨h.2.1.code,h⟩⟩

theorem boundPos (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (tg : Term Γ (fun x => (g x).val)) (tn : Term Γ (fun x => (n x).val))
    (td : Term Γ (fun x => (d x).val)) (tm : Term Γ (fun x => (m x).val))
    (tc : Term Γ (fun x => (c x).val)) (tv : Term Γ (fun x => (v x).val)) :
    Def V Γ (fun x => BoundPos A R (e x) (n x) (d x) (m x) (c x) (v x)) := by
  letI := numOrder H
  have p := hasPos P D rep hi list tg tn td tm tc (v := fun _ => a H) (Term.const _)
  have test : Def V Γ (fun x => ∃ f, Pos A R (e x) (n x) (d x) (m x) (c x) f) :=
    p.congr fun _ => exists_congr fun _ => ⟨And.right,fun f => ⟨f.1.low,f⟩⟩
  exact test.imp (hasPos P D rep hi list tg tn td tm tc tv)

include h in
theorem boundNeg (hi : ∀ x, u x < a H) (list : ∀ x, Lists H (g x).val (e x))
    (j : Fin r) (tg : Term Γ (fun x => (g x).val)) (tq : Term Γ (fun x => (q x).val))
    (ti : Term Γ (fun x => (i x).val)) (tv : Term Γ (fun x => (v x).val)) :
    Def V Γ (fun x => BoundNeg h R (e x) j (q x) (i x) (v x)) := by
  letI := numOrder H
  have w := KeyVar.of_code (k := k) D h hi list tg tq
  have b := Eval.read hi list tg (Eval.number H ti)
  have t := Eval.constAxis (Γ := Γ) (a H)
  have p := hasFailure (num_lt H) P D rep t j w b t
  have test : Def V Γ (fun x => ∃ m D f, Neg h R (e x) j (q x) (i x) m D f) :=
    p.congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      ⟨And.right,fun f => ⟨f.2.1.low,f⟩⟩
  exact test.imp (hasFailure (num_lt H) P D rep t j w b (Eval.axis tv))

end Def
#print axioms Def.boundPos
#print axioms Def.boundNeg
end OmegaY.PTO.Gap.Thin.BoundedDef
