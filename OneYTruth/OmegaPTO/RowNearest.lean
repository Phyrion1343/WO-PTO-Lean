import OneYTruth.OmegaPTO.RowStep

/-! The actual bottom parent and its chain have the familiar nearest-
smaller characterization. For an actual ancestor all intervening
bottom values strictly exceed the ancestral bottom value. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame Canonical

variable {A : Mountain} {w : List Nat} {x y z : Fin (Frame.ofMountain A).width}
  {t : Nat}
local notation "F" => Frame.ofMountain A

theorem bottom_Q (h : build w = .ok A) (n : (F).Normal) (e : x.val + 1 = y.val) :
    (F).Q (bottom n y) = some (bottom n x) := by
  let a : (F).Node := ⟨x,⟨0,Nat.lt_of_lt_of_le (by decide) (n.length_ge_two x)⟩⟩
  have l : ((F).cell (bottom n y)).left = some (ref a) := by
    rw [bottom_shape h,← e,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    rfl
  have u : (F).upper a = some (bottom n x) := by
    have g : 1 < (F).length x := n.length_ge_two x
    simp [Frame.upper,a,bottom,g]
  exact Q_eq_upper_at_equal n.toOrdered l u ((bottom_height n x).trans (bottom_height n y).symm)

theorem previous_bottom (h : build w = .ok A) (n : (F).Normal)
    {p : (F).Node} (q : (F).Q (bottom n y) = some p) :
    ∃ x : Fin (F).width, x.val + 1 = y.val ∧ p = bottom n x := by
  have l := Q_column_lt n.toOrdered q
  change p.1.val < y.val at l
  let z : Fin (F).width := ⟨y.val-1,by have := y.isLt; omega⟩
  have e : z.val + 1 = y.val := by dsimp [z]; omega
  exact ⟨z,e,Option.some.inj (q.symm.trans (bottom_Q h n e))⟩

theorem hit_barrier (h : build w = .ok A) (n : (F).Normal)
    {p : (F).Node} (a : Hit F t (bottom n y) p)
    (l : p.1.val < z.val) (r : z.val ≤ y.val) : t ≤ (F).value (bottom n z) := by
  generalize eq : bottom n y = u at a
  induction a generalizing y with
  | here =>
    rw [← eq] at l
    exact (not_lt_of_ge r l).elim
  | @next u q p reject uq _ ih =>
    subst u
    obtain ⟨b,be,hb⟩ := previous_bottom h n uq
    rcases lt_or_eq_of_le r with lt|e
    · exact ih l (y := b) (by omega) hb.symm
    · have same : z = y := Fin.ext e
      subst z
      exact le_of_not_gt fun ll => reject ⟨n.real_positive _ (bottom_below n y).real,ll⟩

theorem bottom_barrier (h : build w = .ok A) (n : (F).Normal)
    (s : Path F (Row.bump 1 0) x y) (l : x < z) (r : z < y) :
    (F).value (bottom n x) < (F).value (bottom n z) := by
  obtain ⟨q,hq,tr⟩ := (s.bottom_segment n).hit
  obtain ⟨b,e,rfl⟩ := previous_bottom h n hq
  exact hit_barrier h n tr l (by change z.val < y.val at r; omega)

theorem hit_of_barrier (h : build w = .ok A) (n : (F).Normal) (l : x.val ≤ y.val)
    (v : (F).value (bottom n x) < t)
    (r : ∀ z : Fin (F).width, x.val < z.val → z.val ≤ y.val →
      t ≤ (F).value (bottom n z)) : Hit F t (bottom n y) (bottom n x) := by
  generalize e : y.val = i
  induction i using Nat.strongRecOn generalizing y with
  | ind i ih =>
    rcases lt_or_eq_of_le l with lt|eq
    · let b : Fin (F).width := ⟨y.val-1,by have := y.isLt; omega⟩
      have be : b.val+1 = y.val := by dsimp [b]; omega
      exact .next (fun a => not_lt_of_ge (r y lt le_rfl) a.2) (bottom_Q h n be)
        (ih _ (show b.val < i by omega) (by omega)
          (fun z lz rz => r z lz (by omega)) rfl)
    · have a := Fin.ext eq
      subst y
      exact .here (n.real_positive _ (bottom_below n x).real) v

theorem bottom_leg_iff (h : build w = .ok A) (n : (F).Normal) :
    Leg F (Row.bump 1 0) x y ↔ x < y ∧ (F).value (bottom n x) < (F).value (bottom n y) ∧
      ∀ z : Fin (F).width, x < z → z < y →
        (F).value (bottom n y) ≤ (F).value (bottom n z) := by
  constructor
  · intro edge
    have lt := edge.lt n.toOrdered
    obtain ⟨u,p,cp,cu,a,b⟩ := edge
    obtain ⟨bu,bp⟩ := parent_below n a b
    have eu := bu.unique (bottom_below n y) n.toOrdered cu.symm
    have ep := bp.unique (bottom_below n x) n.toOrdered cp.symm
    rw [eu,ep] at a
    refine ⟨lt,(P_value n.toOrdered a).2,fun z lz rz => ?_⟩
    obtain ⟨q,hq,tr⟩ := (P_iff n.toOrdered).mp a
    obtain ⟨b,e,rfl⟩ := previous_bottom h n hq
    exact hit_barrier h n tr lz (by change z.val < y.val at rz; omega)
  · rintro ⟨l,v,r⟩
    change x.val < y.val at l
    let b : Fin (F).width := ⟨y.val-1,by have := y.isLt; omega⟩
    have be : b.val+1 = y.val := by dsimp [b]; omega
    have q := bottom_Q h n be
    have a : (F).P (bottom n y) = some (bottom n x) := by
      refine (P_iff n.toOrdered).mpr ⟨_,q,hit_of_barrier h n (by omega) v ?_⟩
      intro z lz rz
      exact r z lz (show z.val < y.val by omega)
    refine ⟨_,_,rfl,rfl,a,?_⟩
    rw [n.above_row a,bottom_height,bottom_height,Row.B_self]

end OmegaY.PTO
#print axioms OmegaY.PTO.bottom_barrier
#print axioms OmegaY.PTO.bottom_leg_iff

