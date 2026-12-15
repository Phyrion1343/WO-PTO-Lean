import OneYTruth.BareGap.Guard
import OneYTruth.BareGap.Width

/-! # Cofinal fixed-width targets
Pad only in the intermediate presentation submitted to the arithmetic
truth elimination. The order on the fibre is unchanged. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Ordinal
open scoped Classical
variable {n : ℕ} (hn : 0 < n) (m : ℕ)

include hn in
theorem fast : ∃ P : Presentation, NoSearch P.index ∧
    P.lt = Declared.padded standard (domainCode n m) (orderCode n) ∧
    (tree hn m).otp ≤ P.otp := by
  let L := Declared.padded standard (domainCode n m) (orderCode n)
  have b : PrimrecRel L := by
    have d : PrimrecPred (Descent.inside standard (domainCode n m)) := by
      rw [domain_eq]
      exact fibre_pr n m
    have e : PrimrecRel (standard (orderCode n)) := by
      rw [order_eq hn]
      exact primrec_geomComparator n
    have less : PrimrecRel (standard lessIndex) := by rw [standard_less]; exact Primrec.nat_lt
    exact ((d.comp Primrec.fst).not.and ((d.comp Primrec.snd).not.and less)).or
      ((d.comp Primrec.snd).and ((d.comp Primrec.fst).not.or e))
  have p : Presentation.Uniform (fun _ => L) := PrimrecPred.comp b Primrec.snd
  have w : IsWellOrder ℕ L := Declared.well (tree hn m).wo
  let P := Presentation.family (fun _ => L) p (fun _ => w) 0
  exact ⟨P,Presentation.family_noSearch _ _ _ _,rfl,(tree hn m).bound⟩

theorem lift_padded {P : Presentation}
    (e : P.lt = Declared.padded standard (domainCode n m) (orderCode n))
    (d : proves (trueLocal n) (tree hn m)) :
    proves (trueLocal n) (Declared.ofFull P) := by
  apply local_truth
  intro U V M l g t
  letI : Nonempty U := ⟨M.omega⟩
  let H := M.toHeadData
  let W := Tests V
  let D := Reals V
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m₀ := g.frame.aca
  have v : Valid V (fun _ => True) (Original.wo (tree hn m)) := by
    apply sound d (fun q f => False.elim f)
    rintro p (b|⟨p,b,rfl⟩)
    · exact (minus_models n).mpr ⟨M,l⟩ p b
    rw [ax,Eliminate.valid g,Reduct.valid_iff g.frame.non g.frame.sorts]
    exact t.base p (.number b)
  rw [Original.wo,Eliminate.valid g,Reduct.valid_iff g.frame.non g.frame.sorts] at v
  obtain ⟨z⟩ := g.frame.sorts.num
  obtain ⟨S,a⟩ := t.existsSet
  obtain ⟨lin,ti⟩ := (Descent.declared_real m₀ _ _).mp
    (v (fun _ => z) (fun _ => S) (fun _ => a))
  have same : W (indexOf P.index) = Declared.padded W (tree hn m).dom (tree hn m).rel := by
    rw [← (tree hn m).agreement (t.transfer S)]
    exact Second.Uniform.index_eq (t.transfer S) (by rw [standard_order,standard_order]; exact e)
  have a' : IsStrictTotalOrder (Num V) (W (indexOf P.index)) := by
    rw [same]
    exact Declared.linear (Classical.choose_spec m₀.pa).1 lin
  have t' : Induct D (W (indexOf P.index)) := by
    rw [same]
    exact Declared.induction m₀ ti
  exact ⟨{ irrefl := fun x => a'.irrefl x.val
           trans := fun x y z => a'.trans x.val y.val z.val
           trichotomous := fun x y a b => Subtype.ext (a'.trichotomous x.val y.val a b) },
    fun Y hy prog x _ => t' Y hy (fun i ih => prog i trivial fun j _ p => ih j p) x⟩

theorem fixed_lower (d : proves (trueLocal n) (tree hn m)) :
    (tree hn m).otp ≤ pto (minus n) := by
  obtain ⟨P,ns,e,l⟩ := fast hn m
  exact l.trans (unguarded_le ns (lift_padded hn m e d))

theorem lower (ds : ∀ m, proves (trueLocal n) (tree hn m)) :
    seedRank (n+1) ≤ pto (minus n) := by
  apply (tree_lub hn).2
  rintro _ ⟨m,rfl⟩
  exact fixed_lower hn m (ds m)

#print axioms fixed_lower
#print axioms lower
end OmegaY.PTO.Gap.Thin.Bare
