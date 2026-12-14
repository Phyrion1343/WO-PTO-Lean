import OneYTruth.Gap.RowRecScan
import OneYTruth.Gap.RowGrid

/-!
# Induction on the physically realized schedule

Both comparisons of partial histories and the existence of a history
through a given address are bounded properties. They therefore admit
genuine induction via the set of grid ordinals, even for a model whose
ordinal relation is not externally well-founded.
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
    (L : Schedule G r) {s t : Index H k r} {g u : U}

def Small (H : HeadData V) (P : Index H k r → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {s : X → Index H k r},
    Var H Γ s → Def V Γ (fun x => P (s x))

namespace Schedule
include L

theorem induction {P : Index H k r → Prop} (d : Small H P)
    (step : ∀ s, (∀ t, t < s → P t) → P s) : ∀ s, P s := by
  have bad : Def V {id} (fun i => ∃ s : Index H k r, L.map s = i ∧ ¬P s) := by
    refine exIndex ?_
    intro X Γ π m s h
    exact (L.small h (m.term PacketTower.ident)).and (d h).neg
  intro s
  by_contra f
  obtain ⟨i,v,⟨t,rfl,b⟩,l⟩ := PacketTower.minimal H G.grid.2.2.1 bad ⟨_,L.mem _,s,rfl,f⟩
  exact b (step _ fun w a => Classical.byContradiction fun e =>
    l _ ((L.lt _ _).mpr a) ⟨w,rfl,e⟩)

theorem coherent (p : Valid A (read A g) s) (q : Valid A (read A u) t)
    {b : Index H k r} (f : b ≤ s) (l : b ≤ t) (x : Axis H) :
    read A g b x ↔ read A u b x := by
  let W : State H k r := read A g
  let Z : State H k r := read A u
  let P := fun b => b ≤ s → b ≤ t → ∀ x, W b x ↔ Z b x
  have d : Small H P := by
    intro X Γ i d
    refine (d.le (Var.const s)).imp ((d.le (Var.const t)).imp (allAxis ?_))
    intro Y Δ π m v e
    exact (read_small A (Term.const g) _ m (d.comp m) e).iff
      (read_small A (Term.const u) _ m (d.comp m) e)
  refine L.induction (P := P) d ?_ b f l x
  intro i ih fi li y
  have e : Agree W Z i := fun j h => ih j h (h.le.trans fi) (h.le.trans li)
  exact (p _ fi y).trans (e.equiv.trans (q _ li y).symm)

theorem validate (past : ∀ b, b < s →
    ∃ p, Mem V p u ∧ Valid A (read A p) b)
    (calcStep : ∀ b, b ≤ s → ∀ x, read A g b x ↔ clause A (scan A u) b x) :
    Valid A (read A g) s := by
  have earlier (b : Index H k r) (l : b < s) : ∀ x, read A g b x ↔ scan A u b x := by
    obtain ⟨p,m,v⟩ := past _ l
    have eq : Agree (read A p) (scan A u) b := by
      intro j d y
      constructor
      · exact fun h => ⟨p,m,v.restrict d.le,h⟩
      rintro ⟨q,_,w,h⟩
      exact (L.coherent v w d.le le_rfl y).mpr h
    intro x
    have e := (calcStep b l.le x).trans (eq.symm.equiv.trans (v b le_rfl x).symm)
    constructor
    · intro h; exact ⟨_,m,v,e.mp h⟩
    rintro ⟨q,_,w,h⟩
    exact e.mpr ((L.coherent v w le_rfl le_rfl x).mpr h)
  intro b f x
  have q : Agree (scan A u) (read A g) b := fun j l y => (earlier j (l.trans_le f) y).symm
  exact (calcStep b f x).trans q.equiv

end Schedule
#print axioms Schedule.validate
end OmegaY.PTO.Gap.Thin.RowRec
