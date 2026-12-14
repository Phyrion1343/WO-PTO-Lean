import OneYTruth.Gap.RowRecStages
import OneYTruth.Gap.PacketTail

/-!
# Construction of a valid graph for every internal prefix

The pool at a grid point is the actual limit level supplied by the
packet. Earlier graphs are found by scanning this level. The step
places the next graph using the truth row of the following successor.
No externally well-founded relation is used.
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

variable {N : Num V} {G : PacketTower.Data H (k+2) N}
    {s t : Index H k r} {i j u v : U}

theorem build (M : Universe Truth.checks (k+2) true V)
    (P : PairGraph.Defines M.toHeadData A.pair)
    (D : PairGraph.Defines M.toHeadData (Digit A))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (s : Index M.toHeadData k r) :
    ∃ g, Valid A (read A g) s ∧ ∀ z, Mem V z g →
      ∃ t : Index M.toHeadData k r, ∃ x, Code A z t x := by
  let H := M.toHeadData
  obtain ⟨B,p⟩ := write_params P D h k r
  obtain ⟨N,G,o,mo,par,after⟩ := PacketTower.tail M B
  obtain ⟨L⟩ := schedule G r
  let clean := fun g => ∀ z, Mem V z g →
    ∃ t : Index H k r, ∃ x, Code A z t x
  have step (s : Index H k r) (ih : ∀ t, t < s → L.Done A t) :
      ∃ i j, L.StepAt s i j ∧
        ∃ g, Mem V g (G.L j) ∧ Valid A (read A g) s ∧ clean g := by
    have past (t : Index H k r) (l : t < s) :
        ∃ g, Mem V g (G.L (L.tick s)) ∧ Valid A (read A g) t := by
      obtain ⟨i,j,s₀,g,a,v⟩ := ih _ l
      exact ⟨g,G.nested _ _ (L.earlierAt l s₀) (.inl (L.below _)) _ a,v⟩
    obtain ⟨i,j,f⟩ := L.roomAt s
    have m := L.mem s
    let u := G.L (L.tick s)
    have height : Mem V H.height u := G.height _ m
    have tr : Head.Trans V u := G.trans _ (.inl (L.below _))
    have w : Mem V H.omega u := tr _ (G.contains m) _ ((H.old _).mp H.shared)
    have next := G.step (.inl f.1) f.2.1
    have incl := G.nested _ _ f.2.1.1 (.inl f.1)
    have inB (z) (h : z ∈ B) : Mem V z (G.L i) :=
      incl _ (G.nested _ _ (G.inc _ _ (L.above _ after _) m) (.inl (L.below _)) _ (par _ h))
    obtain ⟨d,v,_,r⟩ := G.truth (.inl f.1)
    obtain ⟨g,a,e⟩ := p s u (G.L i) (G.L j) d v (G.trans _ (.inl f.1))
      inB (incl _ height) (incl _ w) (next.level H w) r (G.defn (.inl f.2.2.1) f.2.2.2 r)
    have C := closed_row G m
    refine ⟨i,j,f,g,a,L.validate past (fun _ l => write_iff h l e C incl tr w height),?_⟩
    intro z a
    obtain ⟨_,t,_,x,b,_⟩ := (e _).mp a
    exact ⟨t,x,b⟩
  have done : ∀ t, L.Done A t := by
    refine L.induction (P := L.Done A) (L.done_small P D) ?_
    intro t ih
    obtain ⟨i,j,q,g,a,b,_⟩ := step t ih
    exact ⟨i,j,q,g,a,b⟩
  obtain ⟨_,_,_,g,_,p,c⟩ := step s (fun _ _ => done _)
  exact ⟨g,p,c⟩

def last (H : HeadData V) (k r : ℕ) : Index H k (r+1) :=
  ⟨a H,Fin.last r,fun _ => a H⟩

theorem le_last (s : Index H k (r+1)) : s ≤ last H k r := by
  apply le_of_not_gt
  intro h
  rcases earlier.mp h with l|⟨_,p⟩
  · exact (le_height H s.target).not_gt l
  rcases Prod.Lex.lt_iff.mp p with l|⟨_,i,_,l⟩
  · exact (Fin.le_last s.band).not_gt l
  change restore (a H) < key s i at l
  have e : restore (a H) = ⊤ := by simp [restore]
  rw [e] at l
  exact (le_top : key s i ≤ ⊤).not_gt l

#print axioms build
#print axioms le_last
end OmegaY.PTO.Gap.Thin.RowRec
