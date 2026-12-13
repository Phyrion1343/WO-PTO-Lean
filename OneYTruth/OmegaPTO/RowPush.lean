import OneYTruth.OmegaPTO.RowNested

/-! Right-branch ticket transport. The only additional combinatorial
data beyond the ordinary clean ledger is the ancestor-to-head path. -/
namespace OmegaY.PTO.Table.Ledger
open Geometry Geometry.Frame

variable {F G : Frame} {K r n i x y L : Nat} {M : Table K} {s t : Word K} {j l b : Fin K}
  {D : Ledger F r n M}

namespace Clean
variable (d : D.Clean) (w : Readdress F G K L) (bound : D.FitsIn L) (h : D.Nested)

include d bound h in
theorem report_adjacent (ir : i < r) (jl : j.val+1 = l.val)
    (a : D.active i j (Word.head j s) x) (p : D.active i l (Word.head l s) x) :
    Row.bump (reread D w i s x l) (degree j) = Row.bump (reread D w i s x j) (degree j) := by
  have lt : j < l := by omega
  have de : degree j = degree l + 1 := by unfold degree; omega
  have g := h ir lt a p
  have e := d.shared_bound ir lt a p
  unfold reread
  rw [de] at g e ⊢
  exact w.report_next g (D.full ir p).peak (d.head_bound w bound ir p) e

include d bound h in
theorem report_nested {l : Fin K} (ir : i < r) (jl : j < l)
    (a : D.active i j (Word.head j s) x) (p : D.active i l (Word.head l s) x) :
    (reread D w i s x l).coeff (degree j) = (reread D w i s x j).coeff (degree j) := by
  let b : Fin K := ⟨l.val-1,by omega⟩
  have hb : b.val = l.val-1 := rfl
  have bl : b < l := by omega
  have q := d.previous ir p bl
  have jb : j ≤ b := by omega
  have eq := d.report_adjacent w bound h ir (show b.val+1=l.val by omega) q p
  have g := bump_coeff_same eq (degree_anti.antitone jb)
  rcases lt_or_eq_of_le jb with lt|same
  · exact g.trans (report_nested ir lt a q)
  · exact g.trans (congrArg (fun m => (reread D w i s x m).coeff (degree j)) same.symm)
termination_by l.val

noncomputable def push (d : D.Clean) (w : Readdress F G K L)
    (bound : D.FitsIn L) (h : D.Nested) : Ledger G r n M where
  C x := w.col (D.C x)
  pos := fun {_ _} xy yn => w.mono (D.pos xy yn) (bound yn)
  active := D.active
  T i j s x := w.col (D.T i j s x)
  R i j s x := w.report (D.T i j s x) (D.R i j s x) (degree j)
  valid := D.valid
  ticket := D.ticket
  coherent := by
    intro i j s x y ir a e
    obtain ⟨b,t,u⟩ := D.coherent ir a e
    exact ⟨b,congrArg w.col t,by rw [t,u]⟩
  full := fun {_ _ _ _} ir a => w.report_cover (D.full ir a) (bound (d.legal ir a).2.2)
  order := fun {_ _ _ _ _} ir a b p lt =>
    w.mono (D.order ir a b p lt) (d.head_bound w bound ir b)
  stem := fun {_ j _ _} ir a => w.report_stem (D.full ir a).peak
    (d.head_bound w bound ir a) (degree_lt j)
  band := fun {_ j _ _} ir a =>
    (w.report_band (D.full ir a).peak (d.head_bound w bound ir a) (degree_lt j)).trans (D.band ir a)
  nest := fun {_ _ _ _ _} ir jl a b => d.report_nested w bound h ir jl a b
  exact_path := fun {_ _ _ _} ir xy yn p l hl =>
    w.report_extra (D.full ir (D.live_exact ir xy yn p l)) (D.exact_path ir xy yn p l hl)
      (bound yn)

end Clean
end OmegaY.PTO.Table.Ledger
#print axioms OmegaY.PTO.Table.Ledger.Clean.push

