import OmegaY.Geometry.PathBranch
import OmegaY.Canonical.Domain

/-!
# Genuine fixed-row paths in the executable weak mountain

All row names here are native. In particular the bottom real row is 1
and the first subtraction above the bottom is at row 2. The auxiliary
zero cell never witnesses a position. A leg uses the actual numerical
parent, with its *upper* row as label, even if the endpoint heights differ.
-/
namespace OmegaY.PTO
open Geometry Geometry.Frame

/-- A real node directly below the cut, including the top-node case. -/
structure Below (F : Frame) (β : Row) (u : F.Node) : Prop where
  real : Real u
  lt : F.height u < β
  barrier : ∀ v, F.upper u = some v → β ≤ F.height v

def Ready (F : Frame) (β : Row) (x : Fin F.width) : Prop :=
  ∃ u : F.Node, u.1 = x ∧ Below F β u ∧ ∃ d, β = Row.bump (F.height u) d

def Leg (F : Frame) (β : Row) (x y : Fin F.width) : Prop :=
  ∃ u p : F.Node, p.1 = x ∧ u.1 = y ∧ F.P u = some p ∧ F.aboveHeight u = β

/-- Nonempty transitive closure oriented from the ancestor to the child. -/
inductive Path (F : Frame) (β : Row) (x : Fin F.width) : Fin F.width → Prop
  | one {y} (edge : Leg F β x y) : Path F β x y
  | step {y z} (prev : Path F β x y) (edge : Leg F β y z) : Path F β x z

variable {F : Frame} {α β : Row} {x y z : Fin F.width} {u v p q : F.Node}

theorem Below.maximal (h : Below F β u) (o : F.Ordered)
    (c : v.1 = u.1) (l : F.height v < β) : F.height v ≤ F.height u := by
  cases e : F.upper u with
  | some w =>
    exact height_le_lower_of_lt_upper o e
      (c.trans (upper_spec e).1.symm) (l.trans_le (h.barrier w e))
  | none =>
    rcases v with ⟨a,i⟩
    dsimp only at c
    subst a
    have n : ¬u.2.val + 1 < F.length u.1 := by
      intro r
      simp [Frame.upper,r] at e
    apply (o.rows_strict u.1).monotone
    change i.val ≤ u.2.val
    omega

theorem Below.unique (h : Below F β u) (k : Below F β v) (o : F.Ordered)
    (c : v.1 = u.1) : u = v :=
  node_eq_of_column_height o c.symm
    (le_antisymm (k.maximal o c.symm h.lt) (h.maximal o c k.lt))

theorem parent_below (n : F.Normal) (a : F.P u = some p)
    (b : F.aboveHeight u = β) : Below F β u ∧ Below F β p := by
  obtain ⟨w,uw⟩ := n.upper_of_parent a
  have s := P_value n.toOrdered a
  have l : F.height u < β := by rw [← b,n.above_row a]; exact Row.lt_B _ _
  rw [aboveHeight_of_upper uw] at b
  refine ⟨⟨real_of_value_pos n.toOrdered (s.1.trans s.2),l,?_⟩,
    ⟨real_of_value_pos n.toOrdered s.1,(P_height_le n.toOrdered a).trans_lt l,?_⟩⟩
  · intro v uv
    rw [← Option.some.inj (uw.symm.trans uv),b]
  · intro v pv
    rw [← b]
    exact father_upper_bound_nodes n a uw pv

theorem Leg.lt (e : Leg F β x y) (o : F.Ordered) : x < y := by
  obtain ⟨u,p,rfl,rfl,a,_⟩ := e
  exact P_column_lt o a

theorem Leg.ready (e : Leg F β x y) (n : F.Normal) : Ready F β x ∧ Ready F β y := by
  obtain ⟨u,p,rfl,rfl,a,b⟩ := e
  have d := parent_below n a b
  have be := b.symm.trans (n.above_row a)
  exact ⟨⟨p,rfl,d.2,_,be.trans (Row.bump_eq_of_jump_le le_rfl)⟩,
    ⟨u,rfl,d.1,_,be⟩⟩

theorem Leg.left_unique (e : Leg F β x z) (f : Leg F β y z) (n : F.Normal) : x = y := by
  obtain ⟨u,p,rfl,rfl,a,b⟩ := e
  obtain ⟨v,q,rfl,c,d,l⟩ := f
  have h := (parent_below n a b).1.unique (parent_below n d l).1 n.toOrdered c
  subst v
  rw [Option.some.inj (a.symm.trans d)]

theorem Path.trans (s : Path F β x y) (t : Path F β y z) : Path F β x z := by
  induction t with
  | one e => exact .step s e
  | step _ e ih => exact .step ih e

theorem Path.lt (s : Path F β x y) (o : F.Ordered) : x < y := by
  induction s with
  | one e => exact e.lt o
  | step _ e ih => exact lt_trans ih (e.lt o)

theorem Path.ready (s : Path F β x y) (n : F.Normal) : Ready F β x ∧ Ready F β y := by
  induction s with
  | one e => exact e.ready n
  | step _ e ih => exact ⟨ih.1,(e.ready n).2⟩

theorem Path.suffix (s : Path F β x z) (t : Path F β y z) (n : F.Normal) (l : x < y) :
    Path F β x y := by
  induction s with
  | one e =>
    cases t with
    | one f => exact (ne_of_lt l (e.left_unique f n)).elim
    | step p f =>
      have h := e.left_unique f n
      exact (not_lt_of_ge (p.lt n.toOrdered).le (h ▸ l)).elim
  | step p e ih =>
    cases t with
    | one f => exact (e.left_unique f n) ▸ p
    | step q f => exact ih ((e.left_unique f n).symm ▸ q)

end OmegaY.PTO

