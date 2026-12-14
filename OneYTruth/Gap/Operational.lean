import OneYTruth.Gap.RankTransfer
import OneYTruth.Gap.HeadBackground
import OneYTruth.Gap.Execution

/-! Two interfaces to the paper's upper bound.  An inclusion of the
old part suffices to read back induction. The resource bound of a
compiler may depend on the particular finite proof and order. -/
namespace OmegaY.PTO.Gap
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Readback
namespace Thin.RankTransfer

noncomputable def via {U N : Type} {V : ℕ → U → U → Prop}
    {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
    (H : HeadData V) (e : N ≃ Num V) (B : Background N)
    (g : Inclusion (HeadBackground.inner H e) B)
    (agree : ∀ t x y, Eliminate.relation H t (e x) (e y) ↔ W t x y)
    (source : ∀ p, D p → B.represents p) : Placement H W D where
  B := B
  e := e
  agree := agree
  map := g.map
  mem := g.mem
  nums := g.nums
  pair x y z h := by
    rw [(HeadBackground.head H.model).pair_eq h]
    exact g.pairs _ _
  down := g.transitive
  source := source

theorem induction {U N : Type} {V : ℕ → U → U → Prop}
    {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop} {i : ℕ}
    (M : Model true i V) (e : N ≃ Num V) (B : Background N)
    (g : Inclusion (HeadBackground.inner M.toHeadData e) B)
    (agree : ∀ t x y, Eliminate.relation M.toHeadData t (e x) (e y) ↔ W t x y)
    (source : ∀ p, D p → B.represents p)
    {A : Declared.Order} (pr : Original.proves i A) :
    Induct D (Declared.padded W A.dom A.rel) := by
  letI : Nonempty U := ⟨M.omega⟩
  exact back M (via _ e B g agree source) A
    (sound pr (fun _ h => False.elim h) (model_iff.mpr ⟨M⟩))

end Thin.RankTransfer

namespace Original

theorem program {i : ℕ} {A : Declared.Order}
    (p : Heap.State.Translates (i+2) A.full.lt) : A.otp < b (i+3) := by
  obtain ⟨r,h⟩ := p.realizes
  letI := A.full.wo
  exact A.bound.trans_lt (Challenge.program h)

theorem by_compiler
    (low : ∀ i r, Thin.Defined.Tables true i (i+1) r)
    (compile : ∀ i A, proves i A → Heap.State.Translates (i+2) A.full.lt) :
    (∀ i, b (i+2) ≤ pto i ∧ pto i ≤ b (i+3) ∧ pto i < omegaType) ∧
    (⨆ i, pto i) = omegaType := by
  have upper (i : ℕ) : b (i+3) ∈ upperBounds (types i) := by
    rintro _ ⟨A,p,rfl⟩
    exact (program (compile i A p)).le
  have left (i : ℕ) : b (i+2) ≤ pto i := by
    apply (fixed_fair_lub (i+1)).2
    rintro _ ⟨r,rfl⟩
    obtain ⟨P,h,l⟩ := Reduct.lower (Thin.Defined.lower (low i r))
    exact l.trans ((Declared.full_le P).trans (le_csSup ⟨_,upper i⟩
      ⟨_,(proves_iff _ _).mpr (Declared.accepts P h),rfl⟩))
  have right (i : ℕ) : pto i ≤ b (i+3) := csSup_le' (upper i)
  have lt (i : ℕ) := (right i).trans_lt (rho_lt (root _))
  refine ⟨fun i => ⟨left i,right i,lt i⟩,?_⟩
  have lub : IsLUB (Set.range pto) omegaType := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact (lt i).le
    · intro x hx
      apply (seeds_cofinal 2).2
      rintro _ ⟨i,rfl⟩
      exact (left i).trans (hx ⟨i,rfl⟩)
  exact lub.ciSup_eq

#print axioms Thin.RankTransfer.induction
#print axioms by_compiler
end Original
end OmegaY.PTO.Gap
