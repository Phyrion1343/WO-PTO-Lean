import OneYTruth.OmegaPTO.PublicStart
import OneYTruth.OmegaPTO.TableThree

/-!
# Initial semantic points and private fields

Each point owns four consecutive columns including itself. The anchor
is fixed at column 3 and the last three columns are the sentinel and its
two successors. All assignments outside the semantic domain are unused.
-/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion

variable {F : Frame} {K r n x y : Nat}

theorem U_band (k : 0 < K) (r : Nat) : Table.InBand K r (U K r) :=
  ⟨(Row.coeff_bump_high k).trans (base_coeff k _),fun _ l =>
    (Row.coeff_bump_high (k.trans l)).trans (base_high l _)⟩

structure Layout (F : Frame) (K r n : Nat) where
  positive : 0 < K
  supply : Supply F K
  S : Table.Start F K r n
  v : Fin F.width
  f : Nat → Fin F.width
  X : Nat → Fin F.width
  Y : Nat → Fin F.width
  t : Fin F.width
  w : Fin F.width
  j : Fin F.width
  anchor : v.val = 3
  point : ∀ ⦃x⦄, x < n → (S.C x).val = r+4+4*x
  follow : ∀ ⦃x⦄, x < n → (f x).val = (S.C x).val+1
  left : ∀ ⦃x⦄, x < n → (X x).val = (S.C x).val+2
  right : ∀ ⦃x⦄, x < n → (Y x).val = (S.C x).val+3
  sentinel : t.val = r+4+4*n
  succ1 : w.val = t.val+1
  succ2 : j.val = w.val+1
  last : j.val+1 = F.width

namespace Layout
variable (L : Layout F K r n)

include L in
theorem high : Table.InBand K r (U K r) := U_band L.positive r

theorem order (h : x < n) :
    L.v < L.S.C x ∧ L.S.C x < L.f x ∧ L.f x < L.X x ∧ L.X x < L.Y x ∧ L.Y x < L.t := by
  simp only [Fin.lt_def,L.anchor,L.follow h,L.left h,L.right h,L.point h,L.sentinel]
  omega

theorem separated (xy : x < y) (yn : y < n) : L.Y x < L.S.C y := by
  have xn := xy.trans yn
  rw [Fin.lt_def,L.right xn,L.point xn,L.point yn]
  omega

theorem all (z : Fin F.width) (h : L.v < z) :
    Occurs F z first ∧ Occurs F z second ∧ Path F first L.v z ∧ Path F second L.v z := by
  have l : 1 ≤ L.v.val := by rw [L.anchor]; decide
  have p := L.supply.first_path h
  have q := L.supply.second_path h l
  exact ⟨p.occurs L.supply.normal,q.occurs L.supply.normal,p,q⟩

theorem pair {a b : Fin F.width} (h : L.v ≤ a) (l : a < b) :
    Path F first a b ∧ Path F second a b := by
  have e : 1 ≤ L.v.val := by rw [L.anchor]; decide
  exact ⟨L.supply.first_path l,L.supply.second_path l (Nat.le_trans e h)⟩

theorem ground : Helpers.Ground F L.t.val L.w.val ∧ Helpers.Ground F L.w.val L.j.val := by
  refine ⟨⟨_,_,rfl,rfl,L.supply.first_path ?_⟩,⟨_,_,rfl,rfl,L.supply.first_path ?_⟩⟩
  · rw [Fin.lt_def,L.succ1]; omega
  · rw [Fin.lt_def,L.succ2]; omega

theorem bundle (h : x < n) {a : Row} (p : Peak F 0 (L.S.C x) a) :
    Bundle F (U K r) (Row.bump a 0) (L.S.C x) (L.f x) (L.X x) (L.Y x) := by
  obtain ⟨_,cf,fx,xy,_⟩ := L.order h
  have cx := lt_trans cf fx
  have l : r+1 ≤ (L.S.C x).val := by rw [L.point h]; omega
  exact ⟨L.follow h,fx,L.supply.U_path cx l,L.supply.U_path (lt_trans cx xy) l,
    L.supply.after cx.le xy p.occurs (Nat.zero_le _)⟩

theorem private_fields (h : x < n) : ∃ a, Peak F 0 (L.S.C x) a ∧ Stem 0 1 a ∧
    Bundle F (U K r) (Row.bump a 0) (L.S.C x) (L.f x) (L.X x) (L.Y x) ∧
    ∀ y, L.S.C x < y → Path F (Row.bump a 0) (L.S.C x) y := by
  obtain ⟨a,p,e⟩ := (L.supply.bottom_at (L.S.C x)).peak 0
  exact ⟨a,p,e,L.bundle h p,fun _ l => L.supply.paths l p.occurs (Nat.zero_le _)⟩

end Layout

end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.Layout.private_fields
