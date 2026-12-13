import OneYTruth.OmegaPTO.PublicPaths
import OneYTruth.OmegaPTO.TableStart

/-!
# Installing an initial table in a single finite first expansion

The floor of band i+1 is obtained by i+1 successive degree-K bumps
starting at the bottom real node. For K positive this is the native row
ω^K (i+1). The two technical rows use the native finite convention.
-/
namespace OmegaY.PTO.Public
open Canonical Geometry Geometry.Frame Expansion

def base (K : Nat) : Nat → Row
  | 0 => 1
  | i+1 => Row.bump (base K i) K

abbrev first := Row.bump 1 0
abbrev second := Row.bump first 0
abbrev U (K r : Nat) := Row.bump (base K (r+1)) 0

variable {F : Frame} {K i r n N d : Nat} {x y z : Fin F.width} {a : Row}

theorem base_coeff (k : 0 < K) (i : Nat) : (base K i).coeff K = i := by
  induction i with
  | zero =>
    change Row.coeff (1 : Nat) K = 0
    rw [Row.coeff_nat,if_neg k.ne']
  | succ i ih => rw [base,Row.coeff_bump_at,ih]

theorem base_high (h : K < d) (i : Nat) : (base K i).coeff d = 0 := by
  induction i with
  | zero =>
    change Row.coeff (1 : Nat) d = 0
    rw [Row.coeff_nat,if_neg (Nat.zero_lt_of_lt h).ne']
  | succ i ih => rw [base,Row.coeff_bump_high h,ih]

theorem base_band (k : 0 < K) (i : Nat) : Table.InBand K i (base K (i+1)) :=
  ⟨base_coeff k _,fun _ l => base_high l _⟩

namespace Supply
variable (s : Supply F K)
include s

theorem at_base (i : Nat) (x : Fin F.width) (l : i ≤ x.val) :
    Occurs F x (base K i) := by
  induction i generalizing x with
  | zero => exact s.bottom_at x
  | succ i ih => exact s.propagate ih le_rfl x l

theorem at_first (x : Fin F.width) (l : 1 ≤ x.val) :
    Occurs F x first :=
  s.propagate (i:=0) (fun a _ => s.bottom_at a) (Nat.zero_le _) x l

theorem at_second (x : Fin F.width) (l : 2 ≤ x.val) :
    Occurs F x second :=
  s.propagate s.at_first (Nat.zero_le _) x l

theorem at_U (r : Nat) (x : Fin F.width) (l : r+2 ≤ x.val) :
    Occurs F x (U K r) :=
  s.propagate (s.at_base (r+1)) (Nat.zero_le _) x l

theorem first_path (xy : x < y) : Path F first x y :=
  s.paths xy (s.bottom_at x) (Nat.zero_le _)

theorem second_path (xy : x < y) (l : 1 ≤ x.val) : Path F second x y :=
  s.paths xy (s.at_first x l) (Nat.zero_le _)

theorem U_path (xy : x < y) (l : r+1 ≤ x.val) : Path F (U K r) x y :=
  s.paths xy (s.at_base (r+1) x l) (Nat.zero_le _)

theorem after (xy : x ≤ y) (yz : y < z) (o : Occurs F x a) (dk : d ≤ K) :
    Path F (Row.bump a d) y z := by
  rcases lt_or_eq_of_le xy with l|rfl
  · exact s.ready yz ((s.paths l o dk).ready s.normal).2 dk
  · exact s.paths yz o dk

def start (s : Supply F K) (k : 0 < K) (C : Nat → Fin F.width)
    (inc : ∀ ⦃x y⦄, x < y → y < n → C x < C y)
    (late : ∀ ⦃x⦄, x < n → r ≤ (C x).val) : Table.Start F K r n where
  C := C
  pos := inc
  band := fun {i _} ir xn => ⟨_,s.at_base (i+1) _ (Nat.le_trans ir (late xn)),base_band k i⟩
  paths := fun {_ _ _ _ _} _ xy yn occ _ dk => s.paths (inc xy yn) occ dk.le

end Supply

end OmegaY.PTO.Public
#print axioms OmegaY.PTO.Public.Supply.start
