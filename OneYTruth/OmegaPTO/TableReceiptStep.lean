import OneYTruth.OmegaPTO.TableDiscipline
import OneYTruth.OmegaPTO.RowLedger

/-!
# Reading the third cut as a physical receipt

All old tickets are reread in their right-hand columns. Earlier
ancestors of the original head have strictly smaller labels and are
literally frozen. The same physical paths therefore feed the new head.
-/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical Expansion
open Expansion.Dynamics (Expr)
open scoped Classical
noncomputable section

theorem Shared.peak {A B : Mountain} {m d : Nat} (h : Shared A B m)
    {x : Fin (Frame.ofMountain A).width} {y : Fin (Frame.ofMountain B).width} {a : Row}
    (l : x.val < m) (e : y.val = x.val) (p : Peak (Frame.ofMountain A) d x a) :
    Peak (Frame.ofMountain B) d y a := by
  obtain ⟨u,g,ru,hu⟩ := h.occurs l p.occurs
  refine ⟨⟨u,Fin.ext (g.trans e.symm),ru,hu⟩,?_⟩
  intro b o s
  have rev : Shared B A m := fun i hi => (h i hi).symm
  obtain ⟨v,f,rv,hv⟩ := rev.occurs (e.trans_lt l) o
  exact p.max b ⟨v,Fin.ext (f.trans e),rv,hv⟩ s

namespace Table.Ledger

variable {F G : Frame} {K r n i k x y c u L : Nat} {M : Table K}
  {s t H : Word K} {j l b : Fin K}

theorem Clean.push_labels {D : Ledger F r n M} (d : D.Clean) (w : Readdress F G K L)
    (bound : D.FitsIn L) (h : D.Nested) (lb : D.Labels) :
    (d.push w bound h).Labels := by
  intro i j s x k b t y ir kr a g e
  apply lb ir kr a g
  exact le_antisymm (le_of_not_gt fun l => (w.mono l (d.head_bound w bound ir a)).ne e.symm)
    (le_of_not_gt fun l => (w.mono l (d.head_bound w bound kr g)).ne e)

variable {front : List Nat} {last : Nat} {A : Mountain} {v : Expr}
  {ha : build (front ++ [last]) = .ok A}
  {U α : Row} {f X Y : Fin (Frame.ofMountain A).width}
  {D : Ledger (Frame.ofMountain A) r n M}
local notation "A₀" => (Frame.ofMountain A)

namespace Foreign
variable (q : D.Foreign k c H j) (pay : Payment r n M c u k H)
  (d : D.Clean) (h : D.Nested) (lb : D.Labels) (bound : D.FitsIn front.length)
  (step : RowStep v ha U (D.T k j (Word.head j H) c) X)
  (ev : v.val = front ++ [last]) (dim : MountainKeyDimension A K)
local notation "T₀" => D.T k j (Word.head j H) c
local notation "w" => step.readdress ev dim
local notation "E₀" => d.push (w) bound h
local notation "B₀" => Frame.ofMountain step.B

include q pay h lb in
theorem prefix_lt (nf : (A₀).Normal) (bj : b < j) :
    D.T k b (Word.head b H) c < T₀ :=
  before nf h lb pay.kr bj (D.ticket pay.kr (pay.prefix_ticket _))
    (D.ticket pay.kr (pay.prefix_ticket _)) (q.last.1.2 _ bj)

include q pay lb in
theorem prefix_row (bj : b < j) : (E₀).row k H c b = D.row k H c b := by
  have lt := q.prefix_lt pay h lb (build_normal_of_success ha) bj
  exact (w).report_fixed (x := D.T k b (Word.head b H) c) (fun _ o => step.fixed lt o) _ _

include q pay lb in
theorem prefix_stem : Stem (degree j) (D.row k H c j) ((E₀).row k H c j) := by
  have src := D.live_exact pay.kr pay.cu pay.un pay.pay
  have tgt := (E₀).live_exact pay.kr pay.cu pay.un pay.pay
  have a := shared_prefix (j:=j) src tgt pay.kr
    (fun b bj => (q.prefix_row pay d h lb bound step ev dim bj).symm) le_rfl le_rfl
  exact (stem_bump _ _).symm.trans (a.trans (stem_bump _ _))

include q pay lb in
theorem anchor {z : Fin (B₀).width} (e : z.val = (T₀).val) (bj : b < j) :
    Covers B₀ (degree b) ((E₀).row k H c b) ((E₀).T k b (Word.head b H) c) z := by
  have lt := q.prefix_lt pay h lb (build_normal_of_success ha) bj
  have l : (D.T k b (Word.head b H) c).val < front.length := lt_trans lt step.cut_lt
  have eq : ((E₀).T k b (Word.head b H) c).val = (D.T k b (Word.head b H) c).val := by
    rw [show (E₀).T k b (Word.head b H) c = step.rightCol (D.T k b (Word.head b H) c)
      from rfl, step.col_val l,old,if_pos (show (D.T k b (Word.head b H) c).val < (T₀).val from lt)]
  refine ⟨((E₀).full pay.kr ((E₀).ticket pay.kr (pay.prefix_ticket _))).peak,.inr ?_⟩
  have g := h pay.kr bj (D.ticket pay.kr (pay.prefix_ticket _))
    (D.ticket pay.kr (pay.prefix_ticket _))
  obtain ⟨a,b',ea,eb,p⟩ := step.frozen (g.leg.resolve_left lt.ne) step.cut_lt
  rw [q.prefix_row pay d h lb bound step ev dim bj,Fin.ext (eq.trans ea.symm),
    Fin.ext (e.trans eb.symm)]
  exact p

include q pay lb in
theorem receipt (p : Bundle A₀ U α (T₀) f X Y) (high : InBand K r U) :
    ∃ a : (E₀).Receipt k c u H j, a.head.val = (T₀).val ∧ a.Anchored := by
  have nf := build_normal_of_success ha
  have g := D.live_exact pay.kr pay.cu pay.un pay.pay
  have low : D.beta k H c j < U := by
    apply Row.lt_iff.mpr
    refine ⟨K,fun m km => (D.beta_stem pay.kr g j m km).trans (high.2 m km).symm,?_⟩
    rw [D.beta_band pay.kr g j,high.1]
    exact Nat.succ_lt_succ pay.kr
  have peak := (D.full pay.kr (g j)).peak
  obtain ⟨z,e,path⟩ := p.head_path step peak low
  have nt := build_normal_of_success step.run
  have tc : (T₀).val < step.j.val := by rw [step.boundary]; exact step.cut_lt
  have prior : (E₀).Foreign k c H j := ⟨q.last,q.absent,q.foreign⟩
  have eq : (E₀).T k j (Word.head j H) c = step.j := step.mapped_cut
  have inside {x : Fin (A₀).width} (l : x.val < front.length) (lt : x < T₀) :
      step.rightCol x < z := by
    change (step.rightCol x).val < z.val
    rw [step.col_val l,e,old,if_pos (show x.val < _ from lt)]
    exact lt
  have priorLt := q.label_lt pay d
  have small : H j-1 < n :=
    lt_of_le_of_lt ((Nat.sub_le _ _).trans (pay.fits.2 j)) (pay.cu.trans pay.un)
  have a : (E₀).C (H j-1) < z := inside (bound small) priorLt
  have fresh (y) (yn : y < n) : z ≠ (E₀).C y := by
    change z ≠ step.rightCol (D.C y)
    rcases lt_trichotomy (D.C y) (T₀) with l|v|l
    · exact (inside (bound yn) l).ne.symm
    · rw [v,step.mapped_cut]; exact (path.lt nt.toOrdered).ne
    · exact ((path.lt nt.toOrdered).trans (step.mapped_cut ▸ step.right_mono l (bound yn))).ne
  have earlier : ∀ ⦃i b s x⦄, i < r → (E₀).active i b s x →
      (E₀).T i b s x < (E₀).T k j (Word.head j H) c → (E₀).T i b s x < z := by
    intro i b s x ir a t
    have l := d.head_bound (w) bound ir a
    apply inside l
    rcases lt_trichotomy (D.T i b s x) (T₀) with l|v|l'
    · exact l
    · exact (t.ne (congrArg step.rightCol v)).elim
    · exact (t.not_ge (step.right_mono l' l).le).elim
  have paid : Saturates B₀ (degree j) (D.row k H c j) z ((E₀).T k j (Word.head j H) c) :=
    ⟨step.shared.peak tc e peak,by rw [eq]; exact path⟩
  exact ⟨⟨nt,d.push_clean (w) bound h,pay,prior,z,_,a,fresh,earlier,
    q.prefix_stem pay d h lb bound step ev dim,paid⟩,e,
    fun _ bj => q.anchor pay d h lb bound step ev dim e bj⟩

end Foreign
end Table.Ledger
end
end OmegaY.PTO
#print axioms OmegaY.PTO.Table.Ledger.Foreign.receipt

