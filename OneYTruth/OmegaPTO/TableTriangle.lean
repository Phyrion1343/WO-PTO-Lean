import OneYTruth.OmegaPTO.Table

/-! Preservation of the triangle property and all lower-layer requirements
under a MAX update. No equality between the debits of distinct senders is used. -/
namespace OmegaY.PTO.Table
variable {K n r c u k i j x y z : Nat} {M : Table K} {H t : Word K}

theorem Valid.tri (a : Valid r n M) (ir : i < r) (xy : x ≤ y) (yz : y ≤ z) (zn : z < n)
    (f : t.Fits x) (p : ↑t ≤ M i y z) : ↑t ≤ M i x y ↔ ↑t ≤ M i x z := by
  rcases lt_or_eq_of_le yz with yz|rfl
  · rcases lt_or_eq_of_le xy with xy|rfl
    · exact a.triangle ir xy yz zn f p
    · exact iff_of_true (by rw [a.diag ir (yz.trans zn)]; exact WithBot.coe_le_coe.mpr f.le_full) p
  · rfl

theorem tail_old (cu : c < u) (uy : u ≤ y) (yn : y < n+(u-c)) :
    ∃ a, c ≤ a ∧ a < n ∧ y = old c u a := by
  have b : c ≤ y-(u-c) := by omega
  exact ⟨_,b,by omega,by rw [old_ge b]; omega⟩

namespace Payment
variable (h : Payment r n M c u k H)
include h

theorem old_tri (ir : i < r) (xy : x ≤ y) (yz : y ≤ z) (zn : z < n)
    (f : t.Fits (old c u x)) (p : ↑t ≤ Price.shift c u (M i y z)) :
    ↑t ≤ Price.shift c u (M i x y) ↔ ↑t ≤ Price.shift c u (M i x z) := by
  obtain ⟨s,g,e⟩ := Price.round_old f h.cu
  rw [e (h.shape ir xy (yz.trans_lt zn)),e (h.shape ir (xy.trans yz) zn)]
  exact h.toValid.tri ir xy yz zn g ((e (h.shape ir yz zn)).mp p)

theorem crossing_tri (ir : i < r) (cx : c ≤ x) (xu : x < u) (cy : c ≤ y)
    (yz : y < z) (zn : z < n) (f : t.Fits x)
    (p : ↑t ≤ fire M c u k H i (old c u y) (old c u z)) :
    ↑t ≤ fire M c u k H i x (old c u y) ↔ ↑t ≤ fire M c u k H i x (old c u z) := by
  rw [h.toValid.fire_old h.cu ir yz.le zn] at p
  have g := f.mono (show x ≤ old c u c by rw [old_cut h.cu]; exact xu.le)
  rw [h.cross_iff ir cx xu cy (yz.trans zn) f,h.cross_iff ir cx xu (cy.trans yz.le) zn f,
    h.old_tri ir cy yz.le zn g p]

theorem paid_leg (_ir : i < r) (f : t.Fits c) (lt : i < k ∨ i = k ∧ t < H) :
    ↑t ≤ M i c u := by
  rcases lt with ik | ⟨rfl,low⟩
  · have pos : M k c u ≠ ⊥ := by rw [h.pay]; exact WithBot.coe_ne_bot
    rw [h.lower ik h.kr h.cu.le h.un pos]
    exact WithBot.coe_le_coe.mpr f.le_full
  · rw [h.pay]
    exact WithBot.coe_le_coe.mpr low.le

theorem middle_tri (ir : i < r) (xy : x < y) (cy : c ≤ y) (yu : y < u) (cz : c ≤ z)
    (zn : z < n) (f : t.Fits x)
    (p : ↑t ≤ fire M c u k H i y (old c u z)) :
    ↑t ≤ fire M c u k H i x y ↔ ↑t ≤ fire M c u k H i x (old c u z) := by
  obtain ⟨py,low,rest⟩ := (h.cross_iff ir cy yu cz zn (f.mono xy.le)).mp p
  rw [fire_internal yu,h.triangle ir xy yu h.un f py]
  by_cases xc : x < c
  · have pc := h.paid_leg ir (f.mono xc.le) low
    have fixed := Word.shift_fixed (u := u) f xc
    have more : ↑t ≤ M i c z := (Price.le_shift c u t _).mp (by rw [fixed]; exact rest)
    have left := h.triangle ir xc h.cu h.un f pc
    have right := h.toValid.tri ir xc.le cz zn f more
    have keep := h.toValid.fire_old (k := k) (H := H) h.cu ir (xc.le.trans cz) zn
    rw [old_lt xc] at keep
    rw [keep, ← left, right]
    exact (show ↑t ≤ Price.shift c u (M i x z) ↔ ↑t ≤ M i x z from by
      simpa only [fixed] using Price.le_shift c u t (M i x z)).symm
  · rw [h.cross_iff ir (le_of_not_gt xc) (xy.trans yu) cz zn f]
    exact ⟨fun e => ⟨e,low,rest⟩,fun e => e.1⟩

theorem fire_tri (ir : i < r) (xy : x < y) (yz : y < z) (zn : z < n+(u-c))
    (f : t.Fits x) (p : ↑t ≤ fire M c u k H i y z) :
    ↑t ≤ fire M c u k H i x y ↔ ↑t ≤ fire M c u k H i x z := by
  by_cases zu : z < u
  · rw [fire_internal zu] at p
    rw [fire_internal (yz.trans zu),fire_internal zu]
    exact h.triangle ir xy yz (zu.trans h.un) f p
  obtain ⟨d,cd,dn,rfl⟩ := tail_old h.cu (le_of_not_gt zu) zn
  by_cases yu : y < u
  · by_cases yc : y < c
    · have xc := xy.trans yc
      have yd := yc.trans_le cd
      have py := h.toValid.fire_old (k := k) (H := H) h.cu ir yd.le dn
      have px := h.toValid.fire_old (k := k) (H := H) h.cu ir (xy.trans yd).le dn
      have lo := h.toValid.fire_old (k := k) (H := H) h.cu ir xy.le (yd.trans dn)
      rw [old_lt yc] at py
      rw [old_lt xc] at px
      rw [old_lt xc,old_lt yc] at lo
      rw [py] at p
      rw [lo,px]
      exact h.old_tri ir xy.le yd.le dn (by rw [old_lt xc]; exact f) p
    · exact h.middle_tri ir xy (le_of_not_gt yc) yu cd dn f p
  obtain ⟨b,cb,bn,rfl⟩ := tail_old h.cu (le_of_not_gt yu) (yz.trans zn)
  have bd := (old_strict c u).lt_iff_lt.mp yz
  by_cases new : c ≤ x ∧ x < u
  · exact h.crossing_tri ir new.1 new.2 cb bd dn f p
  obtain ⟨a,rfl⟩ : ∃ a, x = old c u a := by
    by_cases xc : x < c
    · exact ⟨x,(old_lt xc).symm⟩
    obtain ⟨a,_,_,e⟩ := tail_old h.cu (show u ≤ x by omega) ((xy.trans yz).trans zn)
    exact ⟨a,e⟩
  have ab := (old_strict c u).lt_iff_lt.mp xy
  rw [h.toValid.fire_old h.cu ir bd.le dn] at p
  rw [h.toValid.fire_old h.cu ir ab.le bn,h.toValid.fire_old h.cu ir (ab.trans bd).le dn]
  exact h.old_tri ir ab.le bd.le dn f p

theorem fired : Valid r (n+(u-c)) (fire M c u k H) := by
  constructor
  · intro i x y ir xy yn
    by_cases yu : y < u
    · rw [fire_internal yu]
      exact h.shape ir xy (yu.trans h.un)
    obtain ⟨b,cb,bn,rfl⟩ := tail_old h.cu (le_of_not_gt yu) yn
    by_cases xc : x < c
    · have e := h.toValid.fire_old (k := k) (H := H) h.cu ir (xc.le.trans cb) bn
      rw [old_lt xc] at e
      rw [e]
      have v := (h.shape ir (xc.le.trans cb) bn).shift c u
      rwa [old_lt xc] at v
    by_cases xu : x < u
    · exact h.cross_valid ir (le_of_not_gt xc) xu cb bn
    obtain ⟨a,_,_,rfl⟩ := tail_old h.cu (le_of_not_gt xu) (xy.trans_lt yn)
    have ab := (old_strict c u).le_iff_le.mp xy
    rw [h.toValid.fire_old h.cu ir ab bn]
    exact (h.shape ir ab bn).shift c u
  · intro i x ir xn
    by_cases xu : x < u
    · rw [fire_internal xu,h.diag ir (xu.trans h.un)]
    obtain ⟨a,_,an,rfl⟩ := tail_old h.cu (le_of_not_gt xu) xn
    rw [h.toValid.fire_old h.cu ir le_rfl an,h.diag ir an]
    rfl
  · intro i j x y ji ir xy yn p
    by_cases yu : y < u
    · rw [fire_internal yu] at p ⊢
      exact h.lower ji ir xy (yu.trans h.un) p
    obtain ⟨b,cb,bn,rfl⟩ := tail_old h.cu (le_of_not_gt yu) yn
    by_cases xc : x < c
    · have e := h.shift_lower ji ir (xc.le.trans cb) bn
      rw [old_lt xc] at e
      exact e p
    by_cases xu : x < u
    · exact h.leg_lower ji ir (le_of_not_gt xc) xu cb bn p
    obtain ⟨a,_,_,rfl⟩ := tail_old h.cu (le_of_not_gt xu) (xy.trans_lt yn)
    exact h.shift_lower ji ir ((old_strict c u).le_iff_le.mp xy) bn p
  · exact fun ir xy yz zn f p => h.fire_tri ir xy yz zn f p

end Payment
end OmegaY.PTO.Table
#print axioms OmegaY.PTO.Table.Payment.fired

