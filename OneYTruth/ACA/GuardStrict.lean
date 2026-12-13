import OneYTruth.ACA.GuardKB

/-! The guarded comparison is strictly total even in a nonstandard number
model. To separate two strings we use the internal least-number principle
on the positions where their digits differ. No induction over external
subsets of the number sort is required. -/
namespace OneY.PairPTO.ACA.Geo.GuardKB

variable {N : Type} [LinearOrder N] {valid : N → Prop} {len : N → N} {digit : N → N → N}

private theorem kb_irrefl (x : N) : ¬ Lt valid len digit x x := by
  rintro (⟨i,v|l⟩|⟨_,_,⟨k,_,_,_,l⟩|⟨_,l|⟨_,l⟩⟩⟩)
  · exact i v
  all_goals exact lt_irrefl _ l

private theorem end_le {x y : N} (h : len y < len x ∨ len x = len y ∧ x < y) :
    len y ≤ len x :=
  h.elim (fun l => l.le) (fun e => e.1.ge)

private theorem end_trans {x y z : N}
    (a : len y < len x ∨ len x = len y ∧ x < y)
    (b : len z < len y ∨ len y = len z ∧ y < z) :
    len z < len x ∨ len x = len z ∧ x < z := by
  rcases a with a | ⟨e,l⟩
  · exact .inl (lt_of_le_of_lt (end_le b) a)
  rcases b with b | ⟨f,t⟩
  · exact .inl (b.trans_eq e.symm)
  exact .inr ⟨e.trans f,lt_trans l t⟩

private theorem kb_trans (x y z : N) :
    Lt valid len digit x y → Lt valid len digit y z → Lt valid len digit x z := by
  rintro (⟨bad,a⟩|⟨vx,vy,a⟩) (⟨wrong,b⟩|⟨_,vz,b⟩)
  · exact .inl ⟨bad,b.imp_right (lt_trans (a.resolve_left wrong))⟩
  · exact .inl ⟨bad,.inl vz⟩
  · exact (wrong vy).elim
  refine .inr ⟨vx,vz,?_⟩
  rcases a with ⟨k,kx,ky,pre,l⟩ | ⟨pre,last⟩ <;>
    rcases b with ⟨m,my,mz,eq,t⟩ | ⟨eq,fin⟩
  · left
    rcases lt_trichotomy k m with km|rfl|mk
    · exact ⟨k,kx,lt_trans km mz,fun i hi =>
        (pre i hi).trans (eq i (lt_trans hi km)),l.trans_eq (eq k km)⟩
    · exact ⟨k,kx,mz,fun i hi => (pre i hi).trans (eq i hi),lt_trans l t⟩
    · exact ⟨m,lt_trans mk kx,mz,fun i hi =>
        (pre i (lt_trans hi mk)).trans (eq i hi),(pre m mk).trans_lt t⟩
  · by_cases kz : k < len z
    · exact .inl ⟨k,kx,kz,fun i hi =>
        (pre i hi).trans (eq i (lt_trans hi kz)),l.trans_eq (eq k kz)⟩
    · have zk := le_of_not_gt kz
      exact .inr ⟨fun i hi => (pre i (lt_of_lt_of_le hi zk)).trans (eq i hi),
        .inl (lt_of_le_of_lt zk kx)⟩
  · exact .inl ⟨m,lt_of_lt_of_le my (end_le last),mz,fun i hi =>
      (pre i (lt_trans hi my)).trans (eq i hi),(pre m my).trans_lt t⟩
  · exact .inr ⟨fun i hi => (pre i (lt_of_lt_of_le hi (end_le fin))).trans (eq i hi),
      end_trans last fin⟩

variable [Zero N] {M : Model N}

private theorem kb_compare
    (dd : ∀ {f g}, Fn M f → Fn M g → Fn M (fun i => digit (f i) (g i))) (x y : N)
    (a : ¬ Lt valid len digit x y) (b : ¬ Lt valid len digit y x) : x = y := by
  by_cases vx : valid x
  · by_cases vy : valid y
    · have pre (i : N) (ix : i < len x) (iy : i < len y) : digit x i = digit y i := by
        by_contra e
        have test : Ad M (fun j => digit x j ≠ digit y j) :=
          ((dd (M.K x) M.idFn).eq (dd (M.K y) M.idFn)).neg
        obtain ⟨k,ne,least⟩ := M.least test ⟨i,e⟩
        have kx := lt_of_le_of_lt (least i e) ix
        have ky := lt_of_le_of_lt (least i e) iy
        have eq : ∀ j, j < k → digit x j = digit y j :=
          fun j hj => Classical.byContradiction fun u => not_le_of_gt hj (least j u)
        rcases lt_or_gt_of_ne ne with l | g
        · exact a (.inr ⟨vx,vy,.inl ⟨k,kx,ky,eq,l⟩⟩)
        · exact b (.inr ⟨vy,vx,.inl ⟨k,ky,kx,fun j h => (eq j h).symm,g⟩⟩)
      have nx : ¬ (len y < len x ∨ len x = len y ∧ x < y) := fun e =>
        a (.inr ⟨vx,vy,.inr ⟨fun i hi => pre i (lt_of_lt_of_le hi (end_le e)) hi,e⟩⟩)
      have ny : ¬ (len x < len y ∨ len y = len x ∧ y < x) := fun e =>
        b (.inr ⟨vy,vx,.inr ⟨fun i hi => (pre i hi (lt_of_lt_of_le hi (end_le e))).symm,e⟩⟩)
      have eq : len x = len y :=
        le_antisymm (le_of_not_gt fun h => nx (.inl h)) (le_of_not_gt fun h => ny (.inl h))
      exact le_antisymm (le_of_not_gt fun l => ny (.inr ⟨eq.symm,l⟩))
        (le_of_not_gt fun l => nx (.inr ⟨eq,l⟩))
    · exact (b (.inl ⟨vy,.inl vx⟩)).elim
  · by_cases vy : valid y
    · exact (a (.inl ⟨vx,.inl vy⟩)).elim
    exact le_antisymm (le_of_not_gt (fun l => b (.inl ⟨vy,.inr l⟩)))
      (le_of_not_gt (fun l => a (.inl ⟨vx,.inr l⟩)))

/-- Only digit comparisons need to be admitted for strict totality.
The validity and length assumptions match the induction theorem. -/
theorem internal_strict (_dv : Ad M valid) (_dl : Fn M len)
    (dd : ∀ {f g}, Fn M f → Fn M g → Fn M (fun i => digit (f i) (g i))) :
    IsStrictTotalOrder N (Lt valid len digit) where
  irrefl := kb_irrefl
  trans := kb_trans
  trichotomous := kb_compare dd

end OneY.PairPTO.ACA.Geo.GuardKB
#print axioms OneY.PairPTO.ACA.Geo.GuardKB.internal_strict

