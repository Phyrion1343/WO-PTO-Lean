import OneYTruth.OmegaPTO.RowSearch
import OmegaY.Canonical.BuildSplit
import OmegaY.Canonical.ShapeLocality
import OmegaY.Geometry.Executable

/-! Search transport from an old interior column to the new last column.
The first step starts from the same shape (possibly with a new threshold
and address). Each later candidate lives in an unchanged prefix column. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical

variable {F G : Frame} {u p q : F.Node} {z w : G.Node} {t d : Nat}

structure Twin (F G : Frame) (p : F.Node) (w : G.Node) : Prop where
  addr : ref w = ref p
  cell : G.cell w = F.cell p

theorem Twin.value (a : Twin F G p w) : G.value w = F.value p := congrArg Cell.value a.cell
theorem Twin.height (a : Twin F G p w) : G.height w = F.height p := congrArg Cell.row a.cell
theorem Twin.column (a : Twin F G p w) : w.1.val = p.1.val := congrArg Ref.column a.addr

def Forward (F G : Frame) (u : F.Node) (z : G.Node) : Prop :=
  ∀ t, t ≤ F.value u → ∀ p, Probe F u t p → ∃ w, Twin F G p w ∧ Probe G z t w

structure Relay (F G : Frame) (d : Nat) (u : F.Node) (z : G.Node) : Prop where
  real : Real z
  row : G.height z = F.height u
  value : G.value z + d = F.value u
  forward : Forward F G u z

theorem Relay.send (s : Relay F G d u z) (o : G.Ordered) (a : Probe F u (G.value z) p) :
    ∃ w, Twin F G p w ∧ G.P z = some w := by
  obtain ⟨w,b,c⟩ := s.forward _ (by have := s.value; omega) _ a
  exact ⟨w,b,(P_iff o).mpr c⟩

variable {A B : Mountain} {a b : (Frame.ofMountain A).Node}
  {j : (Frame.ofMountain B).Node}

theorem probe_run (o : (Frame.ofMountain A).Ordered) (s : Probe (Frame.ofMountain A) a t b) :
    findParentAux A t a.1.val (ref a) = .ok (ref b) := by
  obtain ⟨q,hq,h⟩ := s
  have e := Executable.findParentAux_toOption o t a.1.val a
  rw [hq,Option.bind_some,h.run o _ (Q_column_lt o hq)] at e
  cases run : findParentAux A t a.1.val (ref a) <;> simp [run, Except.toOption] at e ⊢
  exact e

theorem probe_of_run (o : (Frame.ofMountain A).Ordered)
    (s : findParentAux A t a.1.val (ref a) = .ok (ref b)) :
    Probe (Frame.ofMountain A) a t b := by
  have e := Executable.findParentAux_toOption o t a.1.val a
  rw [s] at e
  cases hq : (Frame.ofMountain A).Q a with
  | none => simp [hq,Except.toOption] at e
  | some q =>
    rw [hq,Option.bind_some] at e
    cases hp : (Frame.ofMountain A).seek t a.1.val q with
    | none => simp [hp,Except.toOption] at e
    | some p =>
      have same : ref b = ref p := by simpa [hp,Except.toOption] using e
      have eq := Executable.ref_injective _ same
      subst p
      exact ⟨q,hq,seek_sound hp⟩

def Shared (A B : Mountain) (m : Nat) : Prop :=
  ∀ i, i < m → A[i]? = B[i]?

theorem Shared.twin {m : Nat} (s : Shared A B m) (h : b.1.val < m) :
    ∃ w, Twin (Frame.ofMountain A) (Frame.ofMountain B) b w := by
  have e := cellAt_eq_of_column_eq (ref := ref b) (s _ h)
  rw [cellAt_of_frame_node] at e
  obtain ⟨w,c,k⟩ := frame_node_of_cellAt e.symm
  exact ⟨w,c,k⟩

/-- Relocation with a changed numerical value. Only the row, left pointer
and complete earlier columns are inspected at a fixed threshold. -/
theorem probe_shape (o : (Frame.ofMountain A).Ordered) (v : (Frame.ofMountain B).Ordered)
    (sh : Shared A B a.1.val) (r : a.1.val ≤ j.1.val)
    (eq : (Frame.ofMountain B).height j = (Frame.ofMountain A).height a)
    (el : ((Frame.ofMountain B).cell j).left = ((Frame.ofMountain A).cell a).left)
    (h : Probe (Frame.ofMountain A) a t b) :
    ∃ w, Twin (Frame.ofMountain A) (Frame.ofMountain B) b w ∧
      Probe (Frame.ofMountain B) j t w := by
  obtain ⟨w,tw⟩ := sh.twin (h.left o)
  obtain ⟨q,hq,tr⟩ := h
  have qj : nextCandidate B (ref j) = .ok (ref q) := by
    have qa := (Executable.nextCandidate_ref_iff o a q).mpr hq
    obtain ⟨l,hl,lt,_,_⟩ := Q_spec o hq
    have left := sh l.1.val lt
    have cell := cellAt_eq_of_column_eq (ref := ref l) left
    have la : ¬a.1.val ≤ l.1.val := not_le_of_gt lt
    have lj : ¬j.1.val ≤ l.1.val := not_le_of_gt (lt.trans_le r)
    change ((Frame.ofMountain B).cell j).row = ((Frame.ofMountain A).cell a).row at eq
    simp only [nextCandidate,← cell,cellAt_of_frame_node,except_bind_ok,el,hl,eq] at qa ⊢
    simp only [not_lt,show (ref a).column = a.1.val from rfl,
      show (ref j).column = j.1.val from rfl,
      show (ref l).column = l.1.val from rfl,la,lj,if_false,left] at qa ⊢
    exact qa
  have hlt := Q_column_lt o hq
  have run : findParentAux A t (j.1.val-1+1) (ref a) = .ok (ref b) := by
    apply (findParentAux_column_iff.mp (probe_run o ⟨q,hq,tr⟩)).run
    change a.1.val ≤ _
    omega
  refine ⟨w,tw,probe_of_run v ?_⟩
  rw [tw.addr,show j.1.val = j.1.val-1+1 by omega]
  have cell := cellAt_eq_of_column_eq (ref := ref q) (sh _ hlt)
  have rem := findParentAux_eq_of_left_columns cell (fun _ l => sh _ (lt_trans l hlt))
    t (j.1.val-1)
  simp only [findParentAux,(Executable.nextCandidate_ref_iff o a q).mpr hq,
    qj,except_bind_ok,cell,rem] at run ⊢
  exact run

end OmegaY.PTO

