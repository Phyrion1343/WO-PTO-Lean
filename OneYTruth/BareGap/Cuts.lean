import OneYTruth.BareGap.MixedRows

/-! # Agreement and two closed points
The searches use only an oracle for the required edge predicates.
Closed point selection at the full old height is applied twice. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {W : MatrixState H r} {R : Edges H r} {δ : Axis H}
theorem agreement (rows : RowsAt d A R)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A 1 r) R (a H) δ)
    (least : FirstDiff R (a H) δ) (p : Prices H r) (x : Axis H) (l : x < δ) :
    R p x δ ↔ R p x (a H) := by
  letI := numOrder H
  by_contra no
  obtain ⟨q,⟨y,ly,bad⟩,minimal⟩ := least ⟨p,x,l,no⟩
  have ih (t : Prices H r) (b : t < q) (z : Axis H) (lz : z < δ) :
      R t z δ ↔ R t z (a H) := by
    by_contra counter
    exact minimal t b ⟨z,lz,counter⟩
  apply bad
  constructor
  · intro low
    obtain ⟨okp,_,fit,req⟩ := (rows δ h.lt.le q y).mp low
    apply (rows (a H) le_rfl q y).mpr
    refine ⟨okp,ly.trans h.lt,fit,?_⟩
    by_contra failed
    obtain ⟨m,D,v,bd,ok,good,sub,absent⟩ := h.negative ly fit failed
    exact absent (req m D ok v ⟨good.code,good.mono,bd,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (bd i)).mpr (good.ends j t i w)⟩ sub)
  · intro top
    obtain ⟨okp,_,fit,req⟩ := (rows (a H) le_rfl q y).mp top
    refine (rows δ h.lt.le q y).mpr ⟨okp,ly,fit,?_⟩
    intro m D ok v good sub
    exact req m D ok v ⟨good.code,good.mono,fun i => (good.low i).trans h.lt,good.inner,
      fun j t i w => (ih _ (sub j t i w) _ (good.low i)).mp (good.ends j t i w)⟩ sub

theorem initial (rows : RowsAt d A R)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A 1 r) R (a H) δ)
    (least : FirstDiff R (a H) δ) (p : Prices H r) (okp : Permitted d p)
    (fit : PTO.Fits (ofLex p).2 δ) : R p δ (a H) := by
  letI := numOrder H
  refine (rows (a H) le_rfl p δ).mpr ⟨okp,h.lt,fit,?_⟩
  intro m D ok v good _
  obtain ⟨g,bd,w,pin⟩ := h.positive ok good
  exact ⟨g,⟨w.code,w.mono,bd,w.inner,
    fun j t i e => (agreement rows h least _ _ (bd i)).mpr (w.ends j t i e)⟩,mask_eq pin⟩


def fixed (H : HeadData V) (i : Fin r) : Prices H r :=
  InternalHull.Price i (PTO.high 1 (Axis H))

theorem fixed_ok (i : Fin r) (l : d ≤ i.val) : Permitted d (fixed H i) :=
  .inr ⟨l,rfl⟩

theorem initial_pair (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (F : Frame V (fun _ => True)) (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (hc : Graph.HC (part V)) (vl : Constructible Truth.checks (part V))
    (no : ¬∃ f, Graph.Surj V f H.omega H.height)
    (w : Readable H W) (sol : Solution d A W) (z : Axis H) (lt : z < a H) :
    ∃ p E, z < p ∧ p < E ∧ E < a H ∧
      ∀ i : Fin r, d ≤ i.val → edges d W (fixed H i) p E := by
  letI := numOrder H
  obtain ⟨proj⟩ := EdgeCode.projections F A h.zero h.succ law mix
  obtain ⟨listing⟩ := HullCatalog.listings H hc vl
  have chains := Search.chain P D h (query d w) ⟨listing,proj,no⟩ F hc
  obtain ⟨L⟩ := chains z lt
  obtain ⟨p,zp,hp⟩ := L.cut A proj no
  obtain ⟨K⟩ := chains p hp.lt
  obtain ⟨E,pE,hE⟩ := K.cut A proj no
  have rows := realize sol
  exact ⟨p,E,zp,pE,hE.lt,fun i l =>
    (agreement rows hE (first hE.lt w) _ p pE).mpr
      (initial rows hp (first hp.lt w) _ (fixed_ok i l) (PTO.high_fits _))⟩

#print axioms agreement
#print axioms initial_pair
end OmegaY.PTO.Gap.Thin.Bare.Endpoint
