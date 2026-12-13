import OneYTruth.OmegaPTO.StaticReads

/-! The reservoir invariant is pointwise. Every original nonterminal
column retains its original label at its most recent physical image.
This preserves all control and endpoint requirements simultaneously. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion Keys

universe u
namespace Static
variable {K r block last : Nat} {X : Type u} [LinearOrder X] {W : Bands K r X}
  {f g f₀ : Nat → X} {front : List Nat} {p : Preparation front last}

def ncols (p : Preparation front last) (block : Nat) : Nat :=
  front.length + block * (front.length - p.root.column)

theorem shift_mono (p : Preparation front last) (block : Nat) : StrictMono (move p block) :=
  copiedKeyColumn_strictMono _ _

theorem moved_lt (p : Preparation front last) (block : Nat) {i : Nat} (hi : i < front.length) :
    move p block i < ncols p block := by
  unfold move copiedKeyColumn ncols
  split <;> omega

omit [LinearOrder X] in
theorem shift_equality {F : Frame} {h : F.Ordered} (e : RealStoredEdge F)
    (eq : ∀ i, i < front.length → f (move p block i) = f₀ i)
    (l : e.lower.1.val = front.length) :
    key h K e (f ∘ move p block) = key h K e f₀ := by
  funext i
  simp only [key,eval,Pi.toLex_apply]
  cases c : tail h K e i with
  | none => rfl
  | some j => simp only [Function.comp_apply,eq _ ((tail_bound h e c).2.trans_eq l)]

theorem moved_hold {F : Frame} {h : F.Ordered} {e : RealStoredEdge F} {y : X}
    (eq : ∀ i, i < front.length → f (move p block i) = f₀ i)
    (l : e.lower.1.val ≤ front.length) (hr : Holds W h e f₀ y) :
    Holds W h e (f ∘ move p block) y :=
  holds_congr hr (fun _ le => eq _ ((le.trans_lt (rawParent_column_lt h e.parent_eq)).trans_le l))

theorem moved_cut (p : Preparation front last) (block : Nat) :
    move p (block+1) p.root.column = ncols p block := by
  have := p.root_before_last
  rw [move,copiedKeyColumn,if_neg (lt_irrefl _),Nat.add_mul,Nat.one_mul]
  unfold ncols
  omega

theorem attach (p : Preparation front last) (block : Nat)
    (start : Inc (front.length+1) f₀)
    (inc : Inc (ncols p block) g)
    (small : ∀ a, a < ncols p block → g a < f₀ p.root.column)
    (frozen : ∀ a, a < p.root.column → g a = f₀ a) :
    ∃ u : Nat → X, Inc (ncols p (block+1)) u ∧
      (∀ a, a < ncols p (block+1) → u a < f₀ front.length) ∧
      (∀ a, a < ncols p block → u a = g a) ∧
      (∀ i, i < front.length → u (move p (block+1) i) = f₀ i) := by
  let δ := (block+1) * (front.length - p.root.column)
  have cut : ncols p block = p.root.column + δ := by
    rw [← moved_cut,move,copiedKeyColumn,if_neg (lt_irrefl _)]
  have endEq : ncols p (block+1) = front.length + δ := rfl
  let u : Nat → X := fun a => if a < ncols p block then g a else f₀ (a-δ)
  have left : ∀ a, a < ncols p block → u a = g a :=
    fun a l => if_pos l
  have right : ∀ a, ¬a < ncols p block → u a = f₀ (a-δ) :=
    fun a l => if_neg l
  have root := p.root_before_last
  refine ⟨u,?_,?_,left,?_⟩
  · intro a b ab bn
    by_cases l : b < ncols p block
    · rw [left _ l,left _ (ab.trans l)]
      exact inc ab l
    rw [right _ l]
    by_cases h : a < ncols p block
    · rw [left _ h]
      rcases (show p.root.column ≤ b-δ by omega).eq_or_lt with e | lt
      · rw [← e]; exact small _ h
      exact (small _ h).trans (start lt (by omega))
    rw [right _ h]
    exact start (by omega) (by omega)
  · intro a an
    by_cases h : a < ncols p block
    · rw [left _ h]
      exact (small _ h).trans (start root (by omega))
    rw [right _ h]
    exact start (by omega) (by omega)
  · intro i hi
    rw [move,copiedKeyColumn]
    split
    · rw [left _ (by omega)]
      exact frozen _ (by omega)
    · change u (i+δ) = _
      rw [right _ (by omega),Nat.add_sub_cancel]

theorem splice_step (d : RootGeometry p) (hl : 1 < last)
    (s : MountainKeyDimension p.initial K)
    (old : Reads W p.initial_valid.toOrdered f₀)
    (now : Reads W (p.spliceMountain_valid hl block).toOrdered f)
    (below : ∀ a, a < ncols p block → f a < f₀ front.length)
    (eq : ∀ i, i < front.length → f (move p block i) = f₀ i) :
    ∃ u : Nat → X, Reads W (p.spliceMountain_valid hl (block+1)).toOrdered u ∧
      (∀ a, a < ncols p (block+1) → u a < f₀ front.length) ∧
      (∀ i, i < front.length → u (move p (block+1) i) = f₀ i) := by
  have w : (Frame.ofMountain p.initial).width = front.length+1 := by
    change p.initial.size = _
    simpa only [List.length_append,List.length_singleton] using build_size p.initial_build
  have wn : (Frame.ofMountain (p.spliceMountain hl block)).width = ncols p block :=
    p.spliceMountain_size hl block
  have wn' : (Frame.ofMountain (p.spliceMountain hl (block+1))).width = ncols p (block+1) :=
    p.spliceMountain_size hl (block+1)
  have root : d.controlEdge.parent.1.val = p.root.column := congrArg Ref.column d.root_ref
  have col : d.controlEdge.lower.1.val = front.length := d.lower_column
  have ctl : Holds W p.initial_valid.toOrdered d.controlEdge (f ∘ move p block) (f₀ front.length) :=
    moved_hold eq col.le (by rw [← col]; exact old.edges _)
  have rn := moved_lt p block p.root_before_last
  unfold Holds at ctl
  rw [root,Function.comp_apply] at ctl
  obtain ⟨g,inc,sm,fix,inner,outer⟩ :=
    compress W (wn ▸ now.inc) below rn ctl
  have same : f (move p block p.root.column) = f₀ p.root.column := eq _ p.root_before_last
  rw [same] at sm
  have frozen : ∀ i, i < p.root.column → g i = f₀ i := by
    intro i l
    have e : move p block i = i := if_pos l
    rw [fix i (by rw [← e]; exact shift_mono _ _ l)]
    exact (congrArg f e).symm.trans (eq i (l.trans p.root_before_last))
  have start : Inc (front.length+1) f₀ := w ▸ old.inc
  obtain ⟨u,ui,ub,ug,um⟩ := attach p block start inc sm frozen
  have un : Inc (Frame.ofMountain (p.spliceMountain hl (block+1))).width u := wn'.symm ▸ ui
  refine ⟨u,⟨un,?_⟩,ub,um⟩
  intro e
  cases origin d hl s block e with
  | kept a z =>
    have low := a.lower.1.isLt.trans_eq wn
    have h := inner _ _ _ low (now.edges a)
    apply from_other z un strictMono_id
    rw [ug _ low]
    exact holds_congr h (fun i le =>
      ug _ ((le.trans_lt (rawParent_column_lt (p.spliceMountain_valid hl block).toOrdered a.parent_eq)).trans low))
  | internal a z =>
    have pop := reads_pop old p.initial_valid.pop.toOrdered
    have low : a.lower.1.val < front.length :=
      lt_of_lt_of_eq (show a.lower.1.val < p.initial.pop.size from a.lower.1.isLt) p.initial_pop_size
    apply from_other z un (shift_mono _ _)
    rw [um _ low]
    exact moved_hold um low.le (pop.edges a)
  | endpoint a z =>
    have parent := (rawParent_column_lt p.initial_valid.toOrdered a.val.parent_eq).trans_eq a.property.1
    have l : Earlier (band K a.val) (key p.initial_valid.toOrdered K a.val (f ∘ move p block))
        (band K d.controlEdge) (key p.initial_valid.toOrdered K d.controlEdge (f ∘ move p block)) := by
      rw [shift_equality a.val eq a.property.1,shift_equality d.controlEdge eq col]
      exact strict (build_normal_of_success p.initial_build) s a.val d.controlEdge
        (Fin.ext (a.property.1.trans col.symm)) a.property.2 _ old.inc.fin
    have hold := moved_hold eq a.property.1.le (old.edges a.val)
    rw [a.property.1] at hold
    have h := outer _ _ a.val (move p block) (shift_mono _ _) (moved_lt _ _ parent) l hold
    rw [same] at h
    apply from_other z un (shift_mono _ _)
    have uc : u (p.spliceMountain hl block).size = f₀ p.root.column := by
      rw [← um _ p.root_before_last,moved_cut]
      exact congrArg u wn
    rw [uc]
    exact holds_congr h (fun i le => ug _ (moved_lt _ _ (le.trans_lt parent)))

theorem reads_cast {M M' : Mountain} (eq : M = M') {h : (Frame.ofMountain M).Ordered}
    (h' : (Frame.ofMountain M').Ordered) (l : Reads W h f) : Reads W h' f := by
  subst M'
  exact l

theorem splice (p : Preparation front last) (hl : 1 < last)
    (s : MountainKeyDimension p.initial K)
    (old : Reads W p.initial_valid.toOrdered f₀) (n : Nat) :
    ∃ f : Nat → X, Reads W (p.spliceMountain_valid hl n).toOrdered f ∧
      (∀ a, a < ncols p n → f a < f₀ front.length) ∧
      (∀ i, i < front.length → f (move p n i) = f₀ i) := by
  induction n with
  | zero =>
    refine ⟨f₀,?_,?_,?_⟩
    · exact reads_cast (p.spliceMountain_zero hl).symm _
        (reads_pop old p.initial_valid.pop.toOrdered)
    · intro a l
      simp only [ncols,Nat.zero_mul,Nat.add_zero] at l
      exact old.inc l (by
        change front.length < p.initial.size
        rw [build_size p.initial_build]
        simp)
    · simp [move,copiedKeyColumn]
  | succ n ih =>
    obtain ⟨d⟩ := p.root_geometry hl
    obtain ⟨f,now,below,eq⟩ := ih
    exact splice_step d hl s old now below eq

end Static
end OmegaY.PTO

#print axioms OmegaY.PTO.Static.splice
