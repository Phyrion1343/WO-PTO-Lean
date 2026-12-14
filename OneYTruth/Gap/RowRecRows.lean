import OneYTruth.Gap.RowRecBuild

/-!
# Reflection rows from the unmodified packet axioms

Split the valid graph at the greatest price and endpoint by its last
digit. Removing this bookkeeping digit is unnecessary: the query
interface tests exactly the first k+2 positions in each band.
-/
namespace OmegaY.PTO.Gap.Thin.RowRec
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

theorem split (A : Raw (Tests V)) (H : HeadData V) (k r : ℕ) (g : U) :
    ∃ T : Fin r → U, ∀ j z, Mem V z (T j) ↔
      Mem V z g ∧ Graph.Entry V z (num A (k+2)) (num A j.val) := by
  have per (j : Fin r) : ∃ u, ∀ z, Mem V z u ↔
      Mem V z g ∧ Graph.Entry V z (num A (k+2)) (num A j.val) := by
    have d : Def V {id} (fun z => Graph.Entry V z (num A (k+2)) (num A j.val)) :=
      Def.entry PacketTower.ident (Term.const _) (Term.const _)
    obtain ⟨p,m,e,w,t⟩ := d
    obtain ⟨q,h,f,σ,r,y⟩ := Def.unary (V := V) m e w g
    obtain ⟨u,b⟩ := Canonical.separate H q h f σ
    rw [r] at b
    exact ⟨u,fun z => (b z).trans (and_congr Iff.rfl ((y _).trans (t _)))⟩
  exact Classical.axiomOfChoice per

theorem extract {g : U} (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : ∀ t : Index H k r, Valid A (read A g) t)
    (clean : ∀ z, Mem V z g → ∃ t : Index H k r, ∃ x, Code A z t x) :
    letI := numOrder H
    ∃ (T : Fin r → U) (R : InternalHull.Rel k r (Axis H)),
      RowMatrix.Represents H A T R ∧ InternalHull.Rows (DiagramCode.language H A k r) R (a H) := by
  letI := numOrder H
  obtain ⟨R,r₀,w⟩ := Valid.rows p
  obtain ⟨T,s⟩ := split A H k r g
  refine ⟨T,R,?_,r₀⟩
  intro j q x y _ v
  rw [w j q x y v]
  constructor
  · rintro ⟨z,m,c⟩
    refine ⟨z,(s _ _).mpr ⟨m,c.band⟩,c.source,c.target,fun i => ?_⟩
    change Graph.Entry V z (num A i.val) (mark H (q i))
    rw [← place_val]
    exact c.digit i
  rintro ⟨z,u,a,b,d⟩
  obtain ⟨m,l⟩ := (s j _).mp u
  obtain ⟨t,w,p⟩ := clean _ m
  obtain ⟨rfl,rfl⟩ := p.matching h j a b l d
  exact ⟨z,m,p⟩

theorem rows (M : Universe Truth.checks (k+2) true V)
    (P : PairGraph.Defines M.toHeadData A.pair)
    (D : PairGraph.Defines M.toHeadData (Digit A))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (r : ℕ) :
    let H := M.toHeadData
    letI := numOrder H
    ∃ (T : Fin (r+1) → U) (R : InternalHull.Rel k (r+1) (Axis H)),
      RowMatrix.Represents H A T R ∧
      InternalHull.Rows (DiagramCode.language H A k (r+1)) R (a H) := by
  obtain ⟨g,q,c⟩ := build M P D h (last M.toHeadData k r)
  exact extract h (fun t => q.restrict (le_last t)) c

#print axioms rows
end OmegaY.PTO.Gap.Thin.RowRec
