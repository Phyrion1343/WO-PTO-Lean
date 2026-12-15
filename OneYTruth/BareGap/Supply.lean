import OneYTruth.BareGap.Done
import OneYTruth.BareGap.Cap

/-! Complete the price recursion at the old height from the bare
local supply. We only use one history at a time. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {b : Fin r} {u c g z : U} {q : Axis H}

variable (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
include P D h

theorem at_clock (lt : b.val < d)
    (clock : Clock V H.height H.omega (b.val+1) q.val c)
    (run : Levels.History.Runs V c g z) (anc : ∃ v t, Levels.Row V g H.height H.carrier v t)
    (prev : ∀ j < b, ∀ y : Axis H, y < a H → Witness d A j y) :
    Has d A z (moving b q) := by
  obtain ⟨S⟩ := plan clock
  obtain ⟨L,F⟩ := PacketTower.family H run
  obtain ⟨_,_,rr⟩ := anc
  have head := (F.unique rr).symm
  have done : S.Done (b := b) (q := q) d A L q := by
    by_contra no
    let fail := fun x : Axis H => x ≤ q ∧ ¬ S.Done (b := b) (q := q) d A L x
    have defn : Def V {Axis.val} fail := by
      have a₀ : Point H {Axis.val} id := Eval.axis (.inl rfl)
      exact ((Eval.axis_lt (Eval.constAxis q) a₀).neg.congr
        (fun _ => not_lt)).and (S.done_small (b := b) (q := q) F P D d).neg
    obtain ⟨x,⟨l,f⟩,good⟩ := least_axis defn ⟨q,le_rfl,no⟩
    obtain ⟨i,e⟩ := S.total (t := x.val) (l.lt_or_eq.imp (fun p => p) (congrArg Axis.val))
    obtain ⟨j,k,mj,p,mk,t⟩ := S.room e
    obtain ⟨lim,hi,mi⟩ := S.lim e
    have G := gate F H head (.inl mk) p t hi lim
    refine f ⟨i,mi,e,j,mj,p,k,mk,t,G.build P D h ?_⟩
    intro s v w
    rcases earlier.mp w with a|⟨a,r⟩
    · exact (old_table P D h d s a).lift (G.trans _ G.carrier)
    have ht : s.target = Canonical.a H := a
    rw [as_moving ht]
    rcases price_lt.mp r with j₀|⟨j₀,x₀⟩
    · have j₁ := Nat.lt_trans (show s.band.val < b.val from j₀) lt
      have u := (v.resolve_right fun t => j₁.not_ge t.1).2
      exact nested_history F S e j₀ (prev _ j₀ _ (u.trans_le ht.le))
    change s.band = b at j₀
    change s.digits 0 < x at x₀
    rw [j₀]
    exact S.earlier_graph F e x₀ (Classical.byContradiction fun e =>
      good _ x₀ ⟨x₀.le.trans l,e⟩)
  obtain ⟨_,_,_,_,_,_,k,mk,_,w⟩ := done
  obtain ⟨_,_,r⟩ := run.2.2.2.2
  rw [F.unique r]
  exact w.lift (F.nested H _ _ mk (.inr rfl))

theorem dynamic (supply : ∀ j < d, Piece V H.height H.carrier H.omega u (j+1))
    (b : Fin r) (lt : b.val < d) (q : Axis H) (low : q < a H) :
    Witness d A b q ∧ Has d A u (moving b q) := by
  revert lt q
  refine (wellFounded_lt (α := Fin r)).induction
    (C := fun j => j.val < d → ∀ q : Axis H, q < a H →
      Witness d A j q ∧ Has d A u (moving j q)) b ?_
  intro b ih lt q low
  obtain ⟨c,g,z,clock,run,anc,sub⟩ := supply _ lt _ low
  have prev : ∀ j < b, ∀ y : Axis H, y < a H → Witness d A j y :=
    fun j m y l => (ih j m (Nat.lt_trans m lt) y l).1
  have p := at_clock P D h lt clock run anc prev
  exact ⟨⟨_,_,_,clock,run,p⟩,p.lift sub⟩

theorem supply_table {n : ℕ} (supply : LocalSupply H n) (r : ℕ) :
    ∃ W : MatrixState H r, Readable H W ∧ Solution (n-1) A W := by
  obtain ⟨z,s⟩ := supply
  obtain ⟨u,p⟩ := (HeadBackground.base H).double H.carrier z
  obtain ⟨v,t⟩ := PacketTower.unionSet H u
  apply complete P D (pool_readable P D (n-1) v)
  intro i l k
  apply Has.step _ l
  rcases (le_height H i.target).lt_or_eq with m|m
  · exact (old_table P D h _ i m).lift (fun _ a => (t _).mpr ⟨_,(p _).mpr (.inl rfl),a⟩)
  have lt := k.resolve_left m.not_lt
  have a := (l.resolve_right fun w => lt.not_ge w.1).2
  have b := (dynamic P D h s i.band lt _ (a.trans_le m.le)).2
  rw [as_moving m]
  exact b.lift (fun _ e => (t _).mpr ⟨_,(p _).mpr (.inr rfl),e⟩)

#print axioms at_clock
#print axioms supply_table

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
