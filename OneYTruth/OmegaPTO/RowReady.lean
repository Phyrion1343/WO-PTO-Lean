import OneYTruth.OmegaPTO.RowSearch

/-! Readiness in one coefficient band. The stem specifies precisely the
coordinates *above* the chosen degree. Within any occurring stem, each
coefficient between the first real row and the maximum is realized. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

def Stem (d : Nat) (a b : Row) : Prop :=
  ∀ i, d < i → a.coeff i = b.coeff i

def Occurs (F : Frame) (x : Fin F.width) (a : Row) : Prop :=
  ∃ u : F.Node, u.1 = x ∧ Real u ∧ F.height u = a

variable {F : Frame} {u v : F.Node} {x y : Fin F.width}
  {a b c : Row} {d : Nat}

theorem Stem.symm (s : Stem d a b) : Stem d b a := fun i hi => (s i hi).symm

theorem Stem.trans (s : Stem d a b) (t : Stem d b c) : Stem d a c :=
  fun i hi => (s i hi).trans (t i hi)

theorem stem_bump (a : Row) (d : Nat) : Stem d (Row.bump a d) a :=
  fun _ l => Row.coeff_bump_high l

theorem Stem.bump_eq (s : Stem d a b) (e : a.coeff d = b.coeff d) :
    Row.bump a d = Row.bump b d := by
  apply Row.bump_eq_of_jump_le
  apply Row.jump_le_iff.mpr
  intro i hi
  rcases lt_or_eq_of_le hi with l | rfl
  · exact s _ l
  · exact e

theorem Stem.coeff_le (s : Stem d a b) (h : a ≤ b) : a.coeff d ≤ b.coeff d :=
  le_of_not_gt fun l => not_lt_of_ge h (Row.lt_iff.mpr ⟨d,s.symm,l⟩)

theorem Stem.bump_lt (s : Stem d a b) (l : a.coeff d < b.coeff d) :
    Row.bump a d < Row.bump b d := by
  apply Row.lt_iff.mpr
  refine ⟨d,(stem_bump _ _).trans (s.trans (stem_bump _ _).symm),?_⟩
  rw [Row.coeff_bump_at,Row.coeff_bump_at]
  omega

theorem climb_below (n : F.Normal) (r : Real u) (l : F.height u < a) :
    ∃ v : F.Node, v.1 = u.1 ∧ F.height u ≤ F.height v ∧ Below F a v := by
  let s := Finset.univ.filter fun i : Fin (F.length u.1) =>
    u.2.val ≤ i.val ∧ F.height ⟨u.1,i⟩ < a
  have mem : u.2 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,l⟩
  let k := s.max' ⟨_,mem⟩
  obtain ⟨_,le,lt⟩ := Finset.mem_filter.mp (show k ∈ s from Finset.max'_mem _ _)
  refine ⟨⟨u.1,k⟩,rfl,(n.rows_strict _).monotone le,
    ⟨lt_of_lt_of_le r le,lt,?_⟩⟩
  rintro ⟨c,i⟩ h
  obtain ⟨hc,hi⟩ := upper_spec h
  dsimp only at hc hi
  subst c
  by_contra! low
  have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,low⟩
  have ik : i.val ≤ k.val := Finset.le_max' s i hs
  omega

theorem ready_bump (n : F.Normal) (r : Real u) (d : Nat) :
    Ready F (Row.bump (F.height u) d) u.1 := by
  obtain ⟨v,c,le,h⟩ := climb_below n r (Row.lt_bump _ d)
  exact ⟨v,c,h,d,Row.bump_eq_of_jump_le (Row.jump_le_of_lt_bump le h.lt)⟩

theorem Path.occurs (s : Path F a x y) (n : F.Normal) : Occurs F y a := by
  obtain ⟨_,u,_,c,h⟩ := s.segment n
  obtain ⟨v,e⟩ := n.upper_exists u h.child.real
    (lt_of_le_of_lt (n.real_positive _ h.parent.real) h.smaller)
  exact ⟨v,(upper_spec e).1.trans c,by unfold Real; rw [(upper_spec e).2]; omega,
    (aboveHeight_of_upper e).symm.trans h.upper⟩

/-- Work down one actual column from a witness with at least the requested
coefficient. Every transition below the desired value would have to skip
a coefficient. The native bottom row is 1, hence the lower bound on a. -/
theorem coefficient_exists (n : F.Normal) (r : Real u) (s : Stem d a (F.height u))
    (l : a.coeff d ≤ (F.height u).coeff d) (one : (1 : Row) ≤ a) :
    ∃ v : F.Node, v.1 = u.1 ∧ Real v ∧ Stem d a (F.height v) ∧
      a.coeff d = (F.height v).coeff d := by
  generalize h : u.2.val = i
  induction i using Nat.strongRecOn generalizing u with
  | ind i ih =>
    rcases lt_or_eq_of_le l with hi | eq
    · by_cases j : 1 < u.2.val
      · obtain ⟨v,rv,vu,cv,iv⟩ := lower_exists n j
        obtain ⟨p,_,row,_⟩ := n.upper_step _ _ rv vu
        let t := Row.jump (F.height v) (F.height p)
        change F.height u = Row.bump (F.height v) t at row
        rw [row] at hi
        have td : t ≤ d := by
          by_contra! low
          rw [Row.coeff_bump_low low] at hi
          omega
        have sv : Stem d a (F.height v) := by
          intro k hk
          rw [s k hk,row,Row.coeff_bump_high (lt_of_le_of_lt td hk)]
        have lv : a.coeff d ≤ (F.height v).coeff d := by
          rcases lt_or_eq_of_le td with lt|eq
          · rw [Row.coeff_bump_high lt] at hi
            exact hi.le
          · rw [eq,Row.coeff_bump_at] at hi
            omega
        obtain ⟨w,c,rest⟩ := ih _ (iv.trans_eq h) rv sv lv rfl
        exact ⟨w,c.trans cv,rest⟩
      · have eq : F.height u = 1 := by
          have same : u = bottom n u.1 := by
            rcases u with ⟨c,k⟩
            exact congrArg (Sigma.mk c) (Fin.ext (le_antisymm (le_of_not_gt j) r : k.val = 1))
          exact (congrArg F.height same).trans (bottom_height _ _)
        exact (not_le_of_gt hi (s.symm.coeff_le (eq.le.trans one))).elim
    · exact ⟨u,rfl,r,s,eq⟩

theorem ready_iff (n : F.Normal) (one : (1 : Row) ≤ a) :
    Ready F (Row.bump a d) x ↔
      ∃ b, Occurs F x b ∧ Stem d a b ∧ a.coeff d ≤ b.coeff d := by
  constructor
  · rintro ⟨u,c,h,t,e⟩
    have eq : d = t := by
      rcases Nat.lt_trichotomy d t with lt | eq | gt
      · have w := congrArg (fun b => Row.coeff b d) e
        rw [Row.coeff_bump_at,Row.coeff_bump_low lt] at w
        omega
      · exact eq
      · have w := congrArg (fun b => Row.coeff b t) e
        rw [Row.coeff_bump_at,Row.coeff_bump_low gt] at w
        omega
    subst t
    refine ⟨_,⟨u,c,h.real,rfl⟩,?_,?_⟩
    · exact (stem_bump a d).symm.trans (e.symm ▸ stem_bump (F.height u) d)
    · have w := congrArg (fun b => Row.coeff b d) e
      rw [Row.coeff_bump_at,Row.coeff_bump_at] at w
      omega
  · rintro ⟨_,⟨u,c,r,rfl⟩,s,l⟩
    obtain ⟨v,cv,rv,sv,ev⟩ := coefficient_exists n r s l one
    rw [sv.bump_eq ev,← c,← cv]
    exact ready_bump n rv d

end OmegaY.PTO

#print axioms OmegaY.PTO.ready_iff

