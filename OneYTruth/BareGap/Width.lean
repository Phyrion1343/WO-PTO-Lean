import OneYTruth.BareGap.Spectrum
import OneYTruth.PairPTO.Exact

/-! # Fixed-width Kleene–Brouwer orders
A declared domain is the exact fibre of the primitive recursive
decoder at width m. In particular there are no dummy predecessors,
no extra root, and no quantifier over initial widths in the WO sentence. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal
open scoped Ordinal Classical
open Nat.Partrec (Code)

def Fibre (n m i : ℕ) := ((Scripts.branch n).read start i).1 = m

theorem fibre_pr (n m : ℕ) : PrimrecPred (Fibre n m) := by
  have e : PrimrecPred ((Scripts.branch n).legal start) :=
    Scripts.primrec_valid_comp (Primrec.const n) Primrec.fst Primrec.snd
  have v : PrimrecRel (fun _ : ℕ => (Scripts.branch n).legal start) := e.comp Primrec.snd
  exact Primrec.eq.comp (Primrec.fst.comp (KB.Code.primrec_unpack v Primrec.id)) (Primrec.const m)

def test (k x _ : ℕ) := Fibre k.unpair.1 k.unpair.2 x

theorem uniform_test : Presentation.Uniform test := by
  have e : PrimrecRel (fun z : ℕ × ℕ × ℕ => (Scripts.branch z.1.unpair.1).legal start) :=
    Scripts.primrec_valid_comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.fst))) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.eq.comp
    (Primrec.fst.comp (KB.Code.primrec_unpack e (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))

noncomputable def fibreCode (n m : ℕ) : Code :=
  (Presentation.family_exists test uniform_test).choose.curry (Nat.pair n m)

noncomputable def compareCode (n : ℕ) : Code :=
  (Presentation.family_exists geomComparator uniform_geomComparator).choose.curry n

theorem programs (n m : ℕ) : NoSearch (fibreCode n m) ∧ NoSearch (compareCode n) :=
  ⟨(Presentation.family_exists test uniform_test).choose_spec.1.curry _,
   (Presentation.family_exists geomComparator uniform_geomComparator).choose_spec.1.curry _⟩

theorem uniform_programs : Primrec₂ fibreCode ∧ Primrec compareCode :=
  ⟨Code.primrec₂_curry.comp (Primrec.const _) Primrec₂.natPair,
   Code.primrec₂_curry.comp (Primrec.const _) Primrec.id⟩

theorem fibre_program (n m x y : ℕ) :
    (fibreCode n m).eval (Nat.pair x y) = Part.some (if Fibre n m x then 1 else 0) := by
  rw [fibreCode,(Presentation.family_exists test uniform_test).choose_spec.2]
  simp [test]

noncomputable def domainCode (n m : ℕ) := some (indexOf (fibreCode n m))
noncomputable def orderCode (n : ℕ) := indexOf (compareCode n)

theorem domain_eq (n m : ℕ) : Descent.inside standard (domainCode n m) = Fibre n m := by
  funext x
  apply propext
  rw [domainCode,Descent.inside,standard_index]
  change (∃ k, 1 ∈ Code.evaln k (fibreCode n m) (Nat.pair x x)) ↔ _
  rw [← Code.evaln_complete,fibre_program,Part.mem_some_iff]
  by_cases h : Fibre n m x <;> simp [h]

theorem order_eq {n : ℕ} (hn : 0 < n) : standard (orderCode n) = geomComparator n :=
  standard_order ⟨compareCode n, geomComparator n,
    (Presentation.family_exists geomComparator uniform_geomComparator).choose_spec.2 n,geomOrder hn⟩

variable {n : ℕ} (hn : 0 < n) (m : ℕ)

noncomputable def tree : Declared.Order where
  dom := domainCode n m
  rel := orderCode n
  domain_dec := by rw [domain_eq]; exact (fibre_pr n m).computablePred
  edge_dec := by
    simp only [Descent.restrict,domain_eq,order_eq hn]
    exact (((fibre_pr n m).comp Primrec.fst).and
      (((fibre_pr n m).comp Primrec.snd).and (primrec_geomComparator n))).computablePred
  wo := by
    rw [order_eq hn]
    letI := geomOrder hn
    change IsWellOrder _ (Subrel (geomComparator n) _)
    infer_instance

noncomputable def nodes (n m : ℕ) :
    (Scripts.branch n).Node (start m) ≃ {x // Descent.inside standard (domainCode n m) x} where
  toFun p := ⟨(Scripts.branch n).write start m p, by
    rw [domain_eq,Fibre,KB.Branching.read_write]⟩
  invFun x := ⟨((Scripts.branch n).read start x.val).2,by
    have h : Fibre n m x.val := (congrFun (domain_eq n m) x.val).mp x.property
    unfold Fibre at h
    have l := (Scripts.branch n).legal_read start x.val
    unfold KB.Branching.legal at l
    rwa [h] at l⟩
  left_inv p := Subtype.ext (congrArg Prod.snd ((Scripts.branch n).read_write start m p))
  right_inv x := by
    apply Subtype.ext
    apply (Scripts.branch n).read_injective start
    rw [KB.Branching.read_write]
    have h : Fibre n m x.val := (congrFun (domain_eq n m) x.val).mp x.property
    unfold Fibre at h
    exact Prod.ext h.symm rfl

noncomputable def treeType (hn : 0 < n) (m : ℕ) : Ordinal.{0} :=
  letI := (Scripts.branch n).order (x := start m) (round_accessible hn m)
  type ((Scripts.branch n).before (start m))

theorem tree_eq : (tree hn m).otp = treeType hn m := by
  symm
  letI := (tree hn m).wo
  letI := (Scripts.branch n).order (x := start m) (round_accessible hn m)
  unfold treeType Declared.Order.otp
  apply type_eq.mpr
  refine ⟨⟨nodes n m,?_⟩⟩
  intro p q
  change standard (orderCode n) ((Scripts.branch n).write start m p)
    ((Scripts.branch n).write start m q) ↔ _
  rw [order_eq hn]
  exact (Scripts.branch n).lt_write start m p q

/-- The lower and upper inequalities use the rank of the tree and
the KB coding lemma respectively. The +1 in the coding estimate is
absorbed by one *additional* strict increase of initial width. -/
theorem tree_bounds :
    roundRank hn m < (tree hn m).otp ∧ (tree hn m).otp ≤ roundRank hn (m+2) := by
  rw [tree_eq]
  have a : Acc (R n) (start m) := round_accessible hn m
  let B := Scripts.branch n
  letI := B.order a
  constructor
  · exact (B.rank_le_root a).trans_lt (typein_lt_type _ _)
  refine (B.type_le a).trans ?_
  rw [← Order.succ_eq_add_one,Order.succ_le_iff]
  exact (roundRank_growth hn m).trans_lt (roundRank_strict hn (Nat.lt_succ_self (m+1)))

theorem tree_lt_seed : (tree hn m).otp < seedRank (n+1) :=
  (tree_bounds hn m).2.trans_lt (roundRank_lt hn (m+2))

theorem tree_lub : IsLUB (Set.range fun m => (tree hn m).otp) (seedRank (n+1)) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact (tree_lt_seed hn i).le
  intro x h
  apply (rounds_lub hn).2
  rintro _ ⟨i,rfl⟩
  exact (tree_bounds hn i).1.le.trans (h ⟨i,rfl⟩)

#print axioms tree_eq
#print axioms tree_bounds
#print axioms tree_lub
end OmegaY.PTO.Gap.Thin.Bare
