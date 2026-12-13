import TBMS.PTO.FormulaFragment
import OneYTruth.ACA.Strong

/-! A non-well-founded level order creates a strictly descending
sequence of senders. The singleton reflection argument also applies
to a nonstandard arithmetic model. -/
namespace TBMS.PTO.Sentence
open OneY.PairPTO OneY.PairPTO.ACA Second Calibration Geo

namespace Local
variable {N : Type} [LinearOrder N] [Zero N] {M : Model N}
  {L Q : N → N → Prop} {R : N → N → N → Prop}

theorem Target.lower (T : Target M Q L R) (x y i j : N)
    (e : R i x y) (xy : L x y) (q : Q j i) :
    ∃ z, L z x ∧ R j z x := by
  obtain ⟨f,hf,_⟩ := M.append 0 0 x
  have a : ∀ k, k < M.S 0 → k = 0 :=
    fun _ l => le_antisymm (M.lt_next_iff.mp l) (M.zero _)
  obtain ⟨g,_,_,lo,_,endp⟩ := T.reflect (M.S 0) 0 (M.S j) i y f (M.lt_next _)
    (by intro k l kl h; exact ((M.zero k).not_gt (kl.trans_eq (a l h))).elim)
    (by intro k h; rwa [a _ h,hf]) (by rwa [hf])
  have b := lo 0 (M.lt_next _)
  have c := endp j 0 (M.lt_next _) (M.lt_next _) q
    (by rw [hf]; exact T.weaken _ _ _ _ q e)
  rw [hf] at b c
  exact ⟨_,b,c⟩

theorem Target.down (T : Target M Q L R) (ti : TI M L) (d : Bin M Q) : TI M Q := by
  apply WO.ti _ d
  rintro ⟨f,df,step⟩
  have no : Ad M (fun x => ∀ i y, R (f i) x y → L x y → False) := by
    apply M.all (p := fun x i => ∀ y, R (f i) x y → L x y → False)
    intro x i dx di
    apply M.all (p := fun k y => R (f (i k)) (x k) y → L (x k) y → False)
    intro k y dk dy
    have u := dx.comp dk
    exact ((T.atom_def (df.comp (di.comp dk)) u dy).and (T.order_def u dy)).neg.of_eq
      (fun _ => not_and)
  have impossible := ti _ no (by
    intro x ih i y e l
    obtain ⟨z,zx,p⟩ := T.lower _ _ _ _ e l (step i)
    exact ih _ zx _ _ p zx)
  exact impossible T.p 0 T.E (T.seed _) T.lt

end Local

variable {N : Type} [Nonempty N] {W : Nat → N → N → Prop} {D : (N → Prop) → Prop}

theorem previous (m : ModelOf numberTruth W D) (n : Nat)
    (ti : Induct D (W (name (n+1)))) : Induct D (W (name n)) := by
  intro P p
  obtain ⟨S,ord,z,s,pred⟩ := (raw_of_truth m).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw S ord z s pred (m.ti_with p)
  have lift {X : N → Prop} (u : Definable W P X) : Ad R.M X := by
    unfold Ad
    rwa [eq]
  have h := m.transfer P
  obtain ⟨e,f⟩ := present n
  obtain ⟨L,l,hl⟩ := defined_graph h (name (n+1))
  obtain ⟨E,j,he⟩ := defined_graph h e
  obtain ⟨Q,_,eQ⟩ := defined_graph h (name n)
  let ρ := fun _ : Nat => (0 : N)
  let a := symbols (name (n+1)) e (name n)
  have laws : Matrix.Laws (data R.toRaw L E Q) := by
    apply (Matrix.real_body (P:=P) _ ρ).mp
    apply (by_symbol hl he eQ ρ _ _ safe_body).mpr
    exact (PairClause.number_real W P a body ρ).mp (h.truth (PairClause.number a body)
      ((PairClause.number_pure a body).mpr pure)
      (fun σ => (PairClause.number_real standard _ a body σ).mpr (f σ)) ρ)
  have id_le : ∀ i j, W (name n) i j → decode W Q (id i) (id j) := by
    rw [eQ]; exact fun _ _ t => t
  obtain ⟨T⟩ := Local.target R (lift l) (lift j) laws R.M.idFn id_le
  have top : TI R.M (decode W L) := by
    rw [hl]
    exact fun _ g => ti _ (m.closed p (eq ▸ g))
  exact T.down top (fun f g => R.relation _ f g) P (lift (Definable.predicate _ _))

theorem bridge : Bridge arithmeticTruth scheme stage where
  forward d := (finite_equivalence d).1 _ ⟨d,le_rfl,rfl⟩
  backward d := by
    apply complete
    intro N i W D non base hyp
    let m : ModelOf numberTruth W D := ⟨non,base⟩
    obtain ⟨U,u⟩ := non
    have high : Induct D (W (name (d+1))) :=
      (real_inductionOn (fun _ => Classical.arbitrary N) (fun _ => U) _).mp
        (hyp _ (Set.mem_singleton _) _ _ (fun _ => u))
    have all (k : Nat) (l : k ≤ d) : Induct D (W (name (k+1))) := by
      suffices ∀ n, k ≤ n → Induct D (W (name (n+1))) → Induct D (W (name (k+1)))
        from this _ l high
      intro n
      induction n with
      | zero =>
        intro e
        rw [Nat.eq_zero_of_le_zero e]
        exact id
      | succ n ih =>
        intro e t
        rcases e.eq_or_lt with rfl|lt
        · exact t
        · exact ih (Nat.le_of_lt_succ lt) (previous m (n+1) t)
    apply from_orders m d
    rintro _ ⟨k,l,rfl⟩
    exact induction_valid (all k l)
  down d := by
    apply complete
    intro N i W D non base hyp
    exact initial _ _ (Nat.le_succ d) (hyp _ (Set.mem_singleton _))

theorem down (d k : Nat) (le : k ≤ d) : Derives aca₀ {scheme d} (scheme k) := by
  apply complete
  intro N i W D non base hyp
  exact initial _ _ le (hyp _ (Set.mem_singleton _))

theorem fragment_lower (d : Nat) : ∃ T, NoSearch T.index ∧
    Proven strongBase {scheme d} T ∧ (stage d).otp ≤ T.otp :=
  strong_cofinal (stage_primitive d) (bridge.forward d)

theorem fragment_upper (d : Nat) :
    epsilonAbove (stage d).otp ∈ upperBounds (spectrum aca₀ {scheme d}) := by
  rintro _ ⟨T,p,rfl⟩
  apply obstruction pa_correct (omega_otp (stage d)) T p
  rintro M _ eq
  rw [Set.mem_singleton_iff.mp eq]
  exact realized M d le_rfl

end TBMS.PTO.Sentence
#print axioms TBMS.PTO.Sentence.bridge
#print axioms TBMS.PTO.Sentence.fragment_lower
#print axioms TBMS.PTO.Sentence.fragment_upper

