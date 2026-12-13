import OneYTruth.OmegaPTO.PublicInitial
import OneYTruth.OmegaPTO.FairExact
import OneYTruth.OmegaPTO.HelperReserve

/-!
# The empty-key simulation

The two low paths are reserved for the sentinel. Each fair atom of
colour i is represented directly on public finite row i+3. A cut at
such a row is stable at every other finite successor used by the proof.
This follows already from readiness of its source column.
-/
namespace OmegaY.PTO.Zero.Native
open Canonical Geometry Geometry.Frame Expansion
open Helpers Fair
open Expansion.Dynamics (GeneratedExpr Desc)

def level : Nat → Row
  | 0 => 1
  | i+1 => Row.bump (level i) 0

abbrev layer (i : Nat) := level (i+3)
theorem increasing : StrictMono level := strictMono_nat_of_lt_succ fun _ => Row.lt_bump _ _

variable {F : Frame} {i j r x y m n : Nat} {a b : Fin F.width} {s : Stage 0 r}

theorem level_one (i : Nat) : (1 : Row) ≤ level i := increasing.monotone (Nat.zero_le _)

theorem down (h : F.Normal) (o : Occurs F a (level i)) (l : j ≤ i) :
    Occurs F a (level j) := by
  induction i,l using Nat.le_induction with
  | base => exact o
  | succ i _ ih => exact ih (o.succ h (level_one i))

theorem available (h : F.Normal) (p : Path F (level (i+1)) a b) (l : j < i+1) :
    Occurs F a (level j) :=
  down h (((p.ready h).1.succ h).occurs) (Nat.le_of_lt_succ l)

theorem stable {front : List Nat} {last : Nat} {A : Mountain} {v : Dynamics.Expr}
    {ha : build (front ++ [last]) = .ok A} {c u : Fin (Frame.ofMountain A).width}
    (p : RowStep v ha (level (i+1)) c u) (j : Nat) : p.Stable (level j) := by
  rcases le_or_gt (i+1) (j+1) with e|e
  · exact .inl (increasing.monotone e)
  have h := build_normal_of_success ha
  have o : Occurs (Frame.ofMountain A) c (level i) :=
    ((show Ready (Frame.ofMountain A) (Row.bump (level i) 0) c from
      ⟨p.p,p.p_col,p.segment.parent,_,p.segment.row.symm.trans
        (Row.bump_eq_of_jump_le le_rfl)⟩).succ h).occurs
  exact .inr (down h o (Nat.le_of_lt_succ e))

structure Board (F : Frame) (s : Stage 0 r) (x : Nat) where
  C : Nat → Fin F.width
  t : Fin F.width
  live : x < s.n
  chain : ∀ {a b}, a < b → b < s.n → Path F secondRow (C a) (C b)
  terminal : ∀ {a}, a < s.n → Path F floorRow (C a) t
  short : ∀ {a}, a ≤ s.pos x → Path F secondRow (C a) t
  link : ∀ {j q a b}, s.A j q a b → Path F (layer j) (C a) (C b)

def Marked (s : Stage 0 r) (x : Nat) (v : GeneratedExpr) : Prop :=
  ∃ (A : Mountain) (B : Board (Frame.ofMountain A) s x) (j : Fin (Frame.ofMountain A).width),
    build v.val.val = .ok A ∧ Path (Frame.ofMountain A) secondRow B.t j

def Loaded (s : Stage 0 r) (x : Nat) (v : GeneratedExpr) (N : Nat) : Prop :=
  ∃ (A : Mountain) (B : Board (Frame.ofMountain A) s x),
    build v.val.val = .ok A ∧ Nonempty (Reserve (Frame.ofMountain A) B.t N)

end OmegaY.PTO.Zero.Native
#print axioms OmegaY.PTO.Zero.Native.stable
