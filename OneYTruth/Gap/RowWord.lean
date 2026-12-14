import OneYTruth.Gap.RowRecIndex
import OneYTruth.Gap.PacketTail

/-! The physical coordinates of reflection steps in the last grid row. -/
namespace OmegaY.PTO.Gap.Thin.RowRec
open Function Reduct BoundedDef RowMatrix
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {k r : ℕ} {N : Num V} {Γ : Set (X → U)} {Δ : Set (Y → U)}
noncomputable section

theorem anchors (H : HeadData V) : ∃ f : ℕ → Axis H, StrictMono f := by
  obtain ⟨z,m,_⟩ := PacketTower.zero H
  let num := {u : U // Mem V u H.omega}
  let next : num → num := fun i =>
    ⟨_,(PacketTower.omega_open H i.val i.property).choose_spec.2⟩
  let v : ℕ → num := Nat.rec ⟨z,m⟩ (fun _ => next)
  refine ⟨fun n => (⟨(v n).val,.inl (H.height_ord.1 _ (omega_below H) _ (v n).property)⟩ :
    {u : U // Mem V u H.height ∨ u = H.height}),strictMono_nat_of_lt_succ ?_⟩
  intro n
  exact (PacketTower.omega_open H (v n).val (v n).property).choose_spec.1

def push (H : HeadData V) (x : Axis H) (y : U) := (base H).pair x.val y

def pack (H : HeadData V) : (k : ℕ) → (Fin k → Axis H) → U
  | 0, _ => (PacketTower.zero H).choose
  | k+1, f => push H (f 0) (pack H k (fun i => f i.succ))

theorem word_push (x : Axis H) {t : U}
    (q : GridFormula.Word V (List.replicate k H.height) t) :
    GridFormula.Word V (List.replicate (k+1) H.height) (push H x t) := by
  rw [List.replicate_succ]
  exact ⟨x.val,t,(base H).pair_spec _ _,x.prop,q⟩

theorem pack_word (f : Fin k → Axis H) :
    GridFormula.Word V (List.replicate k H.height) (pack H k f) := by
  induction k with
  | zero => exact (PacketTower.zero H).choose_spec.2
  | succ k ih => exact word_push _ (ih _)

theorem prior {x y : Axis H} {s t : U}
    (h : x < y ∨ x = y ∧ GridFormula.Earlier V k s t) :
    GridFormula.Earlier V (k+1) (push H x s) (push H y t) := by
  refine ⟨_,_,_,_,(base H).pair_spec _ _,(base H).pair_spec _ _,?_⟩
  exact h.imp id fun a => ⟨congrArg Axis.val a.1,a.2⟩

theorem pack_lt {f g : Fin k → Axis H}
    (h : toLex (fun i => restore (f i)) < toLex (fun i => restore (g i))) :
    GridFormula.Earlier V k (pack H k f) (pack H k g) := by
  induction k with
  | zero =>
    obtain ⟨i,_⟩ := h
    exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨i,e,l⟩ := h
    rw [pack,pack]
    apply prior
    cases i using Fin.cases with
    | zero =>
      left
      have z := (DiagramCode.mark_lt (restore_valid (f 0)) (restore (g 0))).mpr l
      rw [← place_val,← place_val,place_restore,place_restore] at z
      exact z
    | succ i =>
      right
      have h0 : restore (f 0) = restore (g 0) := e _ (Fin.succ_pos _)
      have u := congrArg (place H) h0
      rw [place_restore,place_restore] at u
      exact ⟨u,ih ⟨i,fun j h => e j.succ (Fin.succ_lt_succ_iff.mpr h),l⟩⟩

def address (w : ℕ → Axis H) (s : Index H k r) :=
  push H s.target (push H (w s.band.val) (pack H k s.digits))

theorem address_word (w : ℕ → Axis H) (s : Index H k r) :
    GridFormula.Word V (List.replicate (k+2) H.height) (address w s) :=
  word_push _ (word_push _ (pack_word _))

theorem address_lt {w : ℕ → Axis H} (p : StrictMono w) {s t : Index H k r} (h : s < t) :
    GridFormula.Earlier V (k+2) (address w s) (address w t) := by
  apply prior
  rcases earlier.mp h with l|⟨e,q⟩
  · exact .inl l
  refine .inr ⟨e,prior ?_⟩
  rcases Prod.Lex.lt_iff.mp q with u|⟨u,v⟩
  · exact .inl (p u)
  · exact .inr ⟨congrArg (fun i : Fin r => w i.val) u,pack_lt v⟩

end
#print axioms address_lt
end OmegaY.PTO.Gap.Thin.RowRec
