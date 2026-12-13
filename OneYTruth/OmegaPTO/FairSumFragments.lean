import OneYTruth.OmegaPTO.FairSumOrder

/-!
# Which claims concern single fragments?

On the auxiliary arithmetic-truth base, the fair order and the
reflection sentence imply one another even for a singleton extension.
On the recursive base we give a pair of ordinal bounds for each
singleton. These bounds suffice for the exact external scheme.
-/
namespace OmegaY.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Fair.Code (presentation)

variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}
    {K r : Nat}

theorem reverse_induction (m : ModelOf numberTruth W D)
    (ti : Induct D (W (indexOf (presentation K r).index))) :
    Valid W D (scheme K r) := by
  have p : Presented K (r+1) (presentation K r) :=
    fair_presented rfl (fun {_ _ _ _ _ _ _} => Fair.Code.pr_held K r)
  obtain ⟨P,hp⟩ := m.existsSet
  obtain ⟨i,facts⟩ := p.facts
  have h := m.transfer P
  obtain ⟨L,l,hl⟩ := defined_graph h (indexOf (presentation K r).index)
  obtain ⟨E,e,he⟩ := defined_graph h i
  intro ρ η _
  apply (real_reflection P K (r+1)).mpr
  refine ⟨L,m.closed hp l,E,m.closed hp e,?_,hl.symm ▸ ti⟩
  let a := symbols K (r+1) (indexOf (presentation K r).index) i
  let η' := fun j : Nat => if j = 0 then L else E
  apply (real_decode (D:=D) (η:=η') P K (r+1) _ _ safe_body).mp
  apply (real_copy (η:=η') P K (r+1) hl he _ _ safe_body).mpr
  exact (PairClause.number_real W P a body ρ).mp (h.truth (PairClause.number a body)
    ((PairClause.number_pure a body).mpr pure)
    (fun σ => (PairClause.number_real standard _ a body σ).mpr (facts σ)) ρ)

theorem fragment_truth (K r : Nat) :
    Derives arithmeticTruth {scheme K r} (orderScheme K r) ∧
    Derives arithmeticTruth {orderScheme K r} (scheme K r) := by
  constructor
  · apply complete
    intro N i W D non base hyp
    exact induction_valid (induction ⟨non,base⟩ K r (hyp _ rfl))
  · apply complete
    intro N i W D non base hyp
    obtain ⟨P,hp⟩ := non
    exact reverse_induction ⟨⟨P,hp⟩,base⟩ ((real_inductionOn _ _ _).mp
      (hyp _ rfl (fun _ => Classical.arbitrary N) (fun _ => P) (fun _ => hp)))

theorem fragment_bounds (K r : Nat) :
    (presentation K r).otp ≤ woPTO strongBase {scheme K r} ∧
    woPTO strongBase {scheme K r} ≤ woPTO aca₀ {scheme K r} ∧
    woPTO aca₀ {scheme K r} ≤ epsilonAbove (presentation K r).otp := by
  have h : epsilonAbove (presentation K r).otp ∈ upperBounds (spectrum aca₀ {scheme K r}) := by
    rintro _ ⟨T,p,rfl⟩
    apply obstruction pa_correct (omega_otp (presentation K r)) T p
    rintro M _ e
    rw [Set.mem_singleton_iff.mp e]
    exact fair_sat K M r le_rfl
  obtain ⟨T,_,d,l⟩ := strong_cofinal (Fair.Code.primitive K r) (fragment_truth K r).1
  have incl : spectrum strongBase {scheme K r} ⊆ spectrum aca₀ {scheme K r} := by
    rintro _ ⟨U,p,rfl⟩
    exact ⟨U,strong_sub p,rfl⟩
  have b : BddAbove (spectrum aca₀ {scheme K r}) := ⟨_,h⟩
  exact ⟨l.trans (le_csSup (b.mono incl) ⟨T,d,rfl⟩),
    csSup_le' (fun _ a => le_csSup b (incl a)),csSup_le' h⟩

end OmegaY.PTO.Sentence
#print axioms OmegaY.PTO.Sentence.fragment_truth
#print axioms OmegaY.PTO.Sentence.fragment_bounds
