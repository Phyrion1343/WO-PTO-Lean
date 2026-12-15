import OneYTruth.BareGap.AllAt
import OneYTruth.BareGap.Laws
import OneYTruth.BareGap.Supply
import OneYTruth.BareGap.Cuts
import OneYTruth.Gap.GOneTables

/-! Simultaneous tuple replies at the bare local endpoint. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}


structure Ready (H : HeadData V) (A : Raw (Tests V)) (d r : ℕ) where
  rel : Edges H r
  rows : RowsAt d A rel
  read : Search.Query H rel
  p : Axis H
  E : Axis H
  lo : γ H < p
  mid : p < E
  hi : E < a H
  init : ∀ i : Fin r, d ≤ i.val → rel (fixed H i) p E
  coded : letI := numOrder H
          ∀ (b : Axis H) (u : Prices H r), (∀ i, ValidDigit H ((ofLex u).2 i)) →
            ∀ (n : Num V) (f : Tuple n (Axis H)), TupleCode.Coded H n f →
              DiagramCode.Coded A n (table rel b u f)

theorem ready {n : ℕ} (M : Ground V) (supply : LocalSupply M.toHeadData n)
    (F : Frame V (fun _ => True)) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed M.toHeadData A) (r : ℕ) :
    Nonempty (Ready M.toHeadData A (n-1) r) := by
  let H := M.toHeadData
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  let plus : PairGraph.Defines H (PA.numbers A).plus :=
    ⟨NatPlus.add,NatPlus.add_matrix,NatPlus.add_slots,
      fun w x y u σ => NatPlus.add_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let times : PairGraph.Defines H (PA.numbers A).times :=
    ⟨NatPlus.mul,NatPlus.mul_matrix,NatPlus.mul_slots,
      fun w x y u σ => NatPlus.mul_real H F A h.zero h.succ mix (σ := σ) w x y u⟩
  let P := PairGraph.binary H F A law plus times
  obtain ⟨W,w,sol⟩ := supply_table P D h supply r
  obtain ⟨p,E,l,t,u,i⟩ := initial_pair P D F h law mix M.hc M.vl M.no w sol _ (gamma_lt H)
  exact ⟨⟨_,realize sol,query _ w,p,E,l,t,u,i,Bits.code F h law mix P (query _ w)⟩⟩

theorem Ready.answer (w : Ready H A d r) {u : Prices H r} {x b : Axis H}
    (e : w.rel u x b) :
    letI := numOrder H
    ∀ (n : Num V) (f : Tuple n (Axis H)), TupleCode.Coded H n f → StrictMono f → Low f b →
      Answer (DiagramCode.language H A 1 r) w.rel (table w.rel b u f) f x := by
  letI := numOrder H
  intro n f t m l
  obtain ⟨_,xb,fit,req⟩ := (w.rows b (le_height H b) u x).mp e
  have v : ∀ i, ValidDigit H ((ofLex u).2 i) :=
    fun i y a => (fit.2 i y a).trans_lt (xb.trans_le (le_height H _))
  exact req n _ (w.coded b u v n f t) f ⟨t,m,l,fun _ _ _ _ e => e,
    fun _ _ _ e => e.2⟩ (fun _ _ _ e => e.1)

#print axioms ready
#print axioms Ready.answer

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
