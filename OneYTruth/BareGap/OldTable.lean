import OneYTruth.BareGap.Window
import OneYTruth.BareGap.Relativize
import OneYTruth.BareGap.Old

/-! Old endpoints admit checked graphs in the old model itself. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {s t : Addr H r}

theorem square (H : HeadData V) (b : Old V) :
    ∃ p : Old V, ∀ x y, Mem V x b.val → Mem V y b.val →
      ∃ z, Mem V z p.val ∧ Graph.Pair V z x y := by
  obtain ⟨p,l⟩ := TestGraphs.product H.model b b
  refine ⟨p,?_⟩
  intro x y hx hy
  let X : Old V := ⟨x,H.closed b.property hx⟩
  let Y : Old V := ⟨y,H.closed b.property hy⟩
  obtain ⟨z,a⟩ := Image.pair H.model X Y
  exact ⟨_,(show Mem V z.val p.val from (l _).mpr ⟨X,hx,Y,hy,a⟩),
    (Image.pair_part H _ _ _).mp a⟩

theorem old_space (A : Raw (Tests V)) (d : ℕ) (s : Addr H r) (b : s.target < a H) :
    ∃ p : Old V, ∀ t, Live d t → t ≤ s → ∀ x, x < t.target →
      ∃ z, Mem V z p.val ∧ Record d A z t x := by
  let w₀ : Axis H := ⟨H.omega,.inl (omega_below H)⟩
  let u : Axis H := max s.target w₀
  have m : u < a H := max_lt b (show w₀ < a H from omega_below H)
  obtain ⟨v,l,w⟩ := old_succ H (x := u.val) m
  let B : Old V := ⟨v,((H.ordinals _).mp l).1⟩
  obtain ⟨p,h⟩ := square H B
  obtain ⟨q,k⟩ := square H p
  have inB (x : Axis H) (g : x ≤ u) : Mem V x.val B.val :=
    (w _).mpr (g.lt_or_eq.imp (fun j => j) (congrArg Axis.val))
  have numB (i) : Mem V (num A i) B.val := by
    have o : w₀ ≤ u := le_max_right _ _
    have n := (H.numbers _).mp (Sentence.num A i).property
    apply (w _).mpr
    left
    rcases o.lt_or_eq with a|a
    · exact u.ord.1 _ a _ n
    rw [← a]
    exact n
  refine ⟨q,?_⟩
  intro t e f x g
  have a := (target_mono f).trans (show s.target ≤ u from le_max_left _ _)
  obtain ⟨i,mi,li⟩ := h _ _ (numB t.band.val) (inB _ a)
  obtain ⟨j,mj,lj⟩ := h _ _ (inB _ ((stamp_le e).trans a)) (inB _ (g.le.trans a))
  obtain ⟨z,mz,lz⟩ := k _ _ mi mj
  exact ⟨z,mz,Quad.make lz li lj⟩

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
include P D

theorem old_table (h : letI := numOrder H; KeyDecode.Numbers A) (d : ℕ)
    (s : Addr H r) (b : s.target < a H) : Has d A H.carrier s := by
  let B := fun t : Addr H r => t.target < a H → Has d A H.carrier t
  have small : RowRec.Small H B := by
    intro X Γ i v
    exact (Eval.axis_lt v.target (Eval.constAxis _)).imp (has_def P D d (Term.const _) v)
  refine Endpoint.induction (P := B) small ?_ s b
  intro t ih m
  obtain ⟨p,space⟩ := old_space A d t m
  have w : Local.Def H {id} (Local.Write d A t H.carrier) :=
    Local.write_small P D d (Local.Var.const t) (Local.Term.const H .carrier) (.inl rfl)
  obtain ⟨g,q⟩ := Inside.separate w p
  exact ⟨_,(H.old _).mp g.property,
    finish h (fun _ _ l => ih _ l ((target_mono l.le).trans_lt m)) space q⟩

#print axioms old_table

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
