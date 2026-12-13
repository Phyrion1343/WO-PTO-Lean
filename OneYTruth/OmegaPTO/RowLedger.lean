import OneYTruth.OmegaPTO.RowPush

/-! The transported ticket interpretation remains available for
another step and satisfies the exact frozen-prefix condition. -/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame

variable {F G : Frame} {K r n i x y L : Nat} {M : Table K} {s t : Word K} {j l b : Fin K}
  {D : Ledger F r n M}

namespace Clean
variable (d : D.Clean) (w : Readdress F G K L) (bound : D.FitsIn L) (h : D.Nested)

theorem push_clean : (d.push w bound h).Clean where
  own := fun {_ _ _ _} ir a e => congrArg w.col (d.own ir a e)
  band := by
    intro i x ir xn
    obtain ⟨a,g,q,_⟩ := d.band ir xn
    exact ⟨_,w.occurs (bound xn) g,(w.band (bound xn) g).trans q,w.stem (bound xn) g⟩
  legal := fun {_ _ _ _} ir a => d.legal ir a
  lower := by
    intro i j s x ir a
    change w.col (D.C (s j)) ≤ w.col (D.T i j s x)
    rcases (d.lower ir a).eq_or_lt with e|lt
    · rw [e]
    · exact (w.mono lt (d.head_bound w bound ir a)).le
  tag := by
    intro i j s x y ir a yn e
    change w.col (D.T i j s x) = w.col (D.C y) at e
    apply d.tag ir a yn
    exact le_antisymm (le_of_not_gt fun l => (w.mono l (d.head_bound w bound ir a)).ne e.symm)
      (le_of_not_gt fun l => (w.mono l (bound yn)).ne e)
  parent := fun {_ _ _ _ _} ir a lt => d.parent ir a lt

theorem push_nested : (d.push w bound h).Nested :=
  fun {_ _ _ _ _} ir jl a p => w.report_cover (h ir jl a p) (d.head_bound w bound ir p)

theorem push_fixed (x : Nat)
    (f : ∀ y, y < D.C x → w.Unchanged y) : D.Fixed (d.push w bound h) x := by
  intro i j s ir a l
  have lt := lt_of_le_of_ne (upper w.source ir a)
    (fun e => l.ne (d.tag ir a (d.legal ir a).2.2 e))
  exact ⟨a,w.report_fixed (f _ lt) _ _⟩

open Canonical Expansion
variable {front : List Nat} {last : Nat} {A : Mountain} {v : Dynamics.Expr}
  {ha : build (front ++ [last]) = .ok A}
  {D' : Ledger (Frame.ofMountain A) r n M}
  {c : Nat} {m : Fin (Frame.ofMountain A).width} {β : Row}

/-- The right interpretation of the entire old ledger at the actual
payment. In particular this discharges the auxiliary fixed, own, and
cut premises of Ledger.seam. -/
theorem right_copy (clean : D'.Clean) (nested : D'.Nested) (f : D'.FitsIn front.length)
    (step : RowStep v ha β (D'.C c) m) (ev : v.val = front ++ [last])
    (k : MountainKeyDimension A K) :
    ∃ E : Ledger (Frame.ofMountain step.B) r n M,
      E.Clean ∧ E.Nested ∧ D'.Fixed E c ∧ E.Own ∧ step.j = E.C c ∧
      E.active = D'.active ∧ E.C = step.rightCol ∘ D'.C ∧
      ∀ i j s x, E.T i j s x = step.rightCol (D'.T i j s x) := by
  let w := step.readdress ev k
  have hd := clean.push_clean w f nested
  exact ⟨_,hd,clean.push_nested w f nested,
    clean.push_fixed w f nested c (fun _ l _ o => step.fixed l o),hd.own,
    step.mapped_cut.symm,rfl,rfl,fun _ _ _ _ => rfl⟩

end Clean
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.Clean.right_copy

