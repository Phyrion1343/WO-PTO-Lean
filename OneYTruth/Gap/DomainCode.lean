import OneYTruth.Gap.Declared

/-! A declared recursive well-order may use the empty set, a finite set,
or any recursive subset of the numbers. Only membership in the domain
and the relation restricted to it must be decidable externally. -/
namespace OmegaY.PTO.Gap.Declared
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Second.Formula Descent Readback Geo Ordinal
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {d : Option ℕ} {r : ℕ}

open scoped Classical

structure Order where
  dom : Option ℕ
  rel : ℕ
  domain_dec : ComputablePred (inside standard dom)
  edge_dec : ComputablePred (fun z : ℕ × ℕ => Descent.restrict standard dom rel z.1 z.2)
  wo : IsWellOrder {x // inside standard dom x} (fun x y => standard rel x.val y.val)

noncomputable def Order.otp (T : Order) : Ordinal.{0} :=
  @type {x // inside standard T.dom x} (fun x y => standard T.rel x.val y.val) T.wo

theorem Order.computable (T : Order) :
    ComputablePred (fun z : ℕ × ℕ => padded standard T.dom T.rel z.1 z.2) := by
  have c := T.domain_dec.decide
  have less := (Primrec.nat_lt.comp (Primrec.fst (β := ℕ)) Primrec.snd).computablePred
  apply Computable.computablePred
  apply ((c.comp Computable.snd).cond
    ((c.comp Computable.fst).cond T.edge_dec.decide (Computable.const true))
    ((c.comp Computable.fst).cond (Computable.const false) less.decide)).of_eq
  intro z
  by_cases x : inside standard T.dom z.1 <;> by_cases y : inside standard T.dom z.2 <;>
    simp [x,y,padded,Descent.restrict,standard_less]

noncomputable def Order.full (T : Order) : Presentation :=
  Presentation.ofComputable _ T.computable (well T.wo)

theorem Order.bound (T : Order) : T.otp ≤ T.full.otp := by
  letI := T.wo
  letI := T.full.wo
  apply type_le_iff'.mpr
  exact ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,fun {x y} => within x.property y.property⟩⟩

def agrees (d : Option ℕ) (r t : ℕ) : Formula :=
  Thin.iffF (.rel t 0 1)
    (Thin.alt (.and (.neg (domain d 0)) (.and (.neg (domain d 1)) (.rel lessIndex 0 1)))
      (.and (domain d 1) (Thin.alt (.neg (domain d 0)) (.rel r 0 1))))

theorem agrees_real {ρ : ℕ → N} {η : ℕ → N → Prop} (d : Option ℕ) (r t : ℕ) :
    (agrees d r t).Real W D ρ η ↔ (W t (ρ 0) (ρ 1) ↔ padded W d r (ρ 0) (ρ 1)) := by
  simp only [agrees,Thin.real_iffF,Thin.real_alt,Real,domain_real,padded]

theorem Order.truth (T : Order) : numberTruth (agrees T.dom T.rel (indexOf T.full.index)) := by
  have fo : (agrees T.dom T.rel (indexOf T.full.index)).firstOrder := by
    have a (x : ℕ) : (domain T.dom x).firstOrder := by cases T.dom <;> trivial
    simp only [agrees,Thin.iffF,Thin.alt,imp,firstOrder,a,and_self]
  refine ⟨fo,fun ρ => ?_⟩
  apply (forget_real _ fo standard (fun _ => True) (fun _ => False) ρ (fun _ _ => False)).mp
  rw [agrees_real,standard_order]
  rfl

theorem Order.agreement {P : N → Prop} (T : Order) (h : Transfer standard W P) :
    W (indexOf T.full.index) = padded W T.dom T.rel := by
  funext x y
  have eq := number_valid (D := fun _ => True) h T.truth
    (Function.update (fun _ => x) 1 y) (fun _ _ => False) (fun _ => trivial)
  rw [agrees_real] at eq
  exact propext (by simpa using eq)

theorem decidable_of_presentation (P : Presentation) :
    ComputablePred (fun z : ℕ × ℕ => P.lt z.1 z.2) := by
  let f := fun z : ℕ × ℕ => if P.lt z.1 z.2 then 1 else (0 : ℕ)
  have cf : Computable f := by
    have ev := Code.eval_part.comp (Computable.const P.index)
      (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp
    exact ev.of_eq fun z => P.computes z.1 z.2
  have h := (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℕ))).computablePred
  exact (show ComputablePred (fun z => f z = 1) from
    Computable.computablePred (h.decide.comp cf)).of_eq fun z => by
      by_cases e : P.lt z.1 z.2 <;> simp [f,e]

def ofFull (P : Presentation) : Order where
  dom := none
  rel := indexOf P.index
  domain_dec := (Primrec.eq.comp Primrec.id Primrec.id).computablePred.of_eq
    fun _ => by simp [inside]
  edge_dec := (decidable_of_presentation P).of_eq
    fun _ => by simp [Descent.restrict,inside,standard_order]
  wo := by
    rw [standard_order]
    letI := P.wo
    change IsWellOrder _ (Subrel P.lt (inside standard none))
    infer_instance

theorem full_le (P : Presentation) : P.otp ≤ (ofFull P).otp := by
  letI := P.wo
  letI := (ofFull P).wo
  apply type_le_iff'.mpr
  exact ⟨⟨⟨fun x => ⟨x,trivial⟩,fun _ _ e => congrArg Subtype.val e⟩,fun {x y} => by
    change standard (indexOf P.index) x y ↔ P.lt x y
    rw [standard_order]⟩⟩

end OmegaY.PTO.Gap.Declared
