import OneYTruth.OmegaPTO.PublicInitial
import OneYTruth.OmegaPTO.RowFinite

/-! The initial technical prices and the first infinite-row fence. -/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion

variable {F : Frame} {K r n x : Nat}

theorem Supply.omega (s : Supply F K) (k : 0 < K) (y : Fin F.width) (h : 1 ≤ y.val) :
    Occurs F y (Row.power 1) := by
  have e := s.propagate (d:=1) (i:=0) (fun a _ => s.bottom_at a) k y h
  rw [← Row.bump_eq_of_jump_le (finite_iff.mp finite_base)] at e
  exact e

namespace Layout
variable (L : Layout F K r n)

theorem technical (h : x < n) : ∃ a, Technical F (L.S.C x) a ∧
    Bundle F (U K r) (Row.bump a 0) (L.S.C x) (L.f x) (L.X x) (L.Y x) ∧
    ∀ y, L.S.C x < y → Path F (Row.bump a 0) (L.S.C x) y := by
  obtain ⟨a,p⟩ := Technical.exists_row L.supply.normal (L.S.C x)
  exact ⟨a,p,L.bundle h (p.peak L.supply.normal.toOrdered),
    fun _ l => L.supply.paths l p.last.occurs (Nat.zero_le _)⟩

theorem omega_at {y : Fin F.width} (l : L.v ≤ y) : Occurs F y (Row.power 1) :=
  L.supply.omega L.positive y (Nat.le_trans (show 1 ≤ L.v.val by rw [L.anchor]; decide) l)

theorem semantic (h : x < n) :
    Occurs F (L.S.C x) (Row.power 1) ∧ Occurs F (L.S.C x) (U K r) ∧
    Path F second (L.S.C x) L.t := by
  obtain ⟨v,c,f,g,y⟩ := L.order h
  exact ⟨L.omega_at v.le,L.supply.at_U _ _ (by rw [L.point h]; omega),
    (L.pair v.le (lt_trans c (lt_trans f (lt_trans g y)))).2⟩

end Layout
end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.Layout.technical
#print axioms OmegaY.PTO.Public.Layout.semantic
