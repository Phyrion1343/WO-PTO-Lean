import OneYTruth.Gap.GOneFirst
import OneYTruth.Gap.GOneReadBase
import OneYTruth.Gap.HullListings

/-! Endpoint agreement is needed only for the allowed prices. Invalid
prices vanish at both endpoints. The first difference is taken on the
same sparse schedule used to build the history. -/
namespace OmegaY.PTO.Gap.Thin.GOne
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}


variable {T : Fin 1 → U} {R : Edges H} {δ : Axis H}
    {N : Num V} {G : PacketTower.Data H 1 N} {o : U}

theorem agreement (rows : Restricted H n A R)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A 2 1) R (a H) δ)
    (first : FirstDiff R (a H) δ) (p : Prices H) (x : Axis H) (l : x < δ) :
    R p x δ ↔ R p x (a H) := by
  letI := numOrder H
  by_contra no
  obtain ⟨q,⟨y,ly,bad⟩,minimal⟩ := first ⟨p,x,l,no⟩
  have ih (t : Prices H) (b : t < q) (z : Axis H) (lz : z < δ) :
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

theorem initial (rows : Restricted H n A R)
    (h : letI := numOrder H; InternalHull.Closed (DiagramCode.language H A 2 1) R (a H) δ)
    (first : FirstDiff R (a H) δ) (p : Prices H) (okp : Allowed n p)
    (fit : PTO.Fits (ofLex p).2 δ) : R p δ (a H) := by
  letI := numOrder H
  refine (rows (a H) le_rfl p δ).mpr ⟨okp,h.lt,fit,?_⟩
  intro m D ok v good _
  obtain ⟨g,bd,w,pin⟩ := h.positive ok good
  exact ⟨g,⟨w.code,w.mono,bd,w.inner,
    fun j t i e => (agreement rows h first _ _ (bd i)).mpr (w.ends j t i e)⟩,mask_eq pin⟩

theorem fits (i : Num V) {q x : Axis H} (p : γ H < q) (l : q ≤ x) :
    PTO.Fits (GOneRead.key H i q) x := by
  have d := (number_lt H i).trans p
  constructor
  · intro j k lt
    change (if j = 0 then (↑(number H i) : WithTop (Axis H)) else ↑q) ≤
        (if k = 0 then ↑(number H i) else ↑q)
    split_ifs <;> first | exact le_rfl | exact WithTop.coe_le_coe.mpr d.le | omega
  intro j y e
  change (if j = 0 then (↑(number H i) : WithTop (Axis H)) else ↑q) = ↑y at e
  split at e
  · exact WithTop.coe_injective e ▸ d.le.trans l
  exact WithTop.coe_injective e ▸ l

theorem read_rows (L : Schedule G n o) (rep : Represents H A T R)
    (rows : Restricted H n A R) (P : Enumeration.Projections V)
    (no : ¬ ∃ f, Graph.Surj V f H.omega H.height)
    (chains : letI := numOrder H
      ∀ z, z < a H → Nonempty (HullClosure.Chain H (DiagramCode.Coded A) R z)) :
    GOneRead.Rows H A n R := by
  letI := numOrder H
  refine ⟨fun b l p x h => ((rows b l p x).mp h).2.2.2,?_,?_⟩
  · intro b lb i hi q q' x gq lt edge
    obtain ⟨_,l,fit,req⟩ := (rows b lb _ _).mp edge
    have u : q ≤ x := fit.2 1 _ rfl
    refine (rows b lb _ _).mpr ⟨hi,l,fits i gq (lt.le.trans u),?_⟩
    intro m D d f h s
    exact req m D d f h (fun j t v w => (s j t v w).trans
      (GOneRead.price_lower (.inr ⟨rfl,lt⟩)))
  obtain ⟨C⟩ := chains _ (gamma_lt H)
  obtain ⟨u,gu,hu⟩ := C.cut A P no
  obtain ⟨K⟩ := chains u hu.lt
  obtain ⟨b,ub,hb⟩ := K.cut A P no
  have fu := first_diff L rep rows hu.lt
  have fb := first_diff L rep rows hb.lt
  refine ⟨u,b,gu,ub,hb.lt,fun i hi => (agreement rows hb fb _ _ ub).mpr ?_⟩
  exact initial rows hu fu _ hi (fits i gu le_rfl)

#print axioms read_rows
end OmegaY.PTO.Gap.Thin.GOne
