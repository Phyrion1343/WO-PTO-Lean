import OneYTruth.OmegaPTO.TableTrace

/-!
# Mixed components and tickets containing new labels

In a mixed component the two halves are determined by different
thresholds. We recover both halves, include the critical payment layer,
and prove that a new label on a registered ticket forces a new member.
-/
namespace OmegaY.PTO.Table.Payment

variable {K n r c u i k x y a b z : Nat} {H t : Word K} {M : Table K}
variable (h : Payment r n M c u k H)
include h

private theorem across (ir : i < r) (cz : c ≤ z) (xu : x < u)
    (zx : Edge (n+(u-c)) (fire M c u k H) i t z x)
    (zy : Edge (n+(u-c)) (fire M c u k H) i t z (old c u y)) :
    Joined n M i t x u ∧ Edge n M i (Word.cut c t) c y ∧ (i < k ∨ i = k ∧ t < H) := by
  have zu := zx.1.trans_lt xu
  have cy : c ≤ y := by
    by_contra! no
    have e := zy.1
    rw [old_lt no] at e
    omega
  have yn : y < n := by
    have e := zy.2.1
    rw [old_ge cy] at e
    omega
  obtain ⟨p,l,q⟩ := (h.cross_iff ir cz zu cy yn zy.2.2.1).mp zy.2.2.2
  have f := zx.2.2.1
  refine ⟨⟨z,⟨zx.1,xu.trans h.un,f,?_⟩,zu.le,h.un,f,p⟩,?_,l⟩
  · have e := zx.2.2.2
    rwa [fire_internal xu] at e
  · apply (h.old_edge ir f zu).mp
    refine ⟨(old_strict c u).monotone cy,zy.2.1,f.mono ?_,?_⟩
    · rw [old_cut h.cu]; exact zu.le
    · rwa [h.toValid.fire_old h.cu ir cy yn]

theorem mixed_new (ir : i < r) (xu : x < u) (j : Fin K) (new : c ≤ t j)
    (e : Joined (n+(u-c)) (fire M c u k H) i t x (old c u y)) :
    Joined n M i t x u ∧ Joined n M i (Word.cut c t) c y ∧
      (i < k ∨ i = k ∧ t < H ∧ Word.cut c t < H ∧
        ∃ a, a < j ∧ (∀ l, l < a → t l = H l) ∧ t a < H a) := by
  obtain ⟨z,zx,zy⟩ := e
  obtain ⟨p,q,l⟩ := h.across ir (new.trans (zx.2.2.1.2 j)) xu zx zy
  refine ⟨p,q.joined h.toValid ir,l.imp_right ?_⟩
  rintro ⟨eq,lt⟩
  exact ⟨eq,lt,(Word.cut_le c _).trans_lt lt,Word.new_earlier zx.2.2.1 h.fits new lt⟩

/-- The left half projects to the old component of u. The right half
with all old vertices included is exactly the capped component of c. -/
theorem mixed_classes (ir : i < r) (xu : x < u) (j : Fin K) (new : c ≤ t j)
    (e : Joined (n+(u-c)) (fire M c u k H) i t x (old c u y)) :
    (∀ a, a < u → (Joined (n+(u-c)) (fire M c u k H) i t x a ↔ Joined n M i t u a)) ∧
    (∀ b, Joined (n+(u-c)) (fire M c u k H) i t x (old c u b) ↔
      Joined n M i (Word.cut c t) c b) := by
  obtain ⟨p,q,_⟩ := h.mixed_new ir xu j new e
  constructor
  · intro a au
    rw [h.left_component xu au]
    exact ⟨fun z => p.symm.trans z h.toValid ir,fun z => p.trans z h.toValid ir⟩
  · intro b
    have w := h.right_component (a := y) (b := b) ir e.symm.fits xu
    exact ⟨fun z => q.trans (w.mp (e.symm.trans z h.fired ir)) h.toValid ir,
      fun z => e.trans (w.mpr (q.symm.trans z h.toValid ir)) h.fired ir⟩

theorem mixed_frozen (ir : i < r) (xu : x < u) (frozen : ∀ j, t j < c)
    (e : Joined (n+(u-c)) (fire M c u k H) i t x (old c u y)) :
    Joined n M i t x y ∧ ∃ z, z ≤ c ∧ Joined n M i t x z := by
  have eq : Word.cut c t = t := funext fun j => min_eq_left (frozen j).le
  obtain ⟨z,zx,zy⟩ := e
  by_cases zc : z < c
  · have zu := zx.1.trans_lt xu
    have p : Edge n M i t z x := by
      have e := zx.2.2.2
      rw [fire_internal xu] at e
      exact ⟨zx.1,xu.trans h.un,zx.2.2.1,e⟩
    have q : Edge n M i t z y := by
      have w := h.old_edge (a := z) (b := y) ir zx.2.2.1 zu
      rw [old_lt zc,eq] at w
      exact w.mp zy
    exact ⟨⟨z,p,q⟩,z,zc.le,(p.joined h.toValid ir).symm⟩
  obtain ⟨p,q,l⟩ := h.across ir (le_of_not_gt zc) xu zx zy
  rw [eq] at q
  have leg : Edge n M i t c u := ⟨h.cu.le,h.un,q.2.2.1,h.paid_leg ir q.2.2.1 l⟩
  have xc := p.trans (leg.joined h.toValid ir).symm h.toValid ir
  exact ⟨xc.trans (q.joined h.toValid ir) h.toValid ir,c,le_rfl,xc⟩

theorem frozen_classes (ir : i < r) (xu : x < u) (frozen : ∀ j, t j < c)
    (e : Joined (n+(u-c)) (fire M c u k H) i t x (old c u y)) :
    ∀ b, Joined (n+(u-c)) (fire M c u k H) i t x (old c u b) ↔ Joined n M i t x b := by
  intro b
  have eq : Word.cut c t = t := funext fun j => min_eq_left (frozen j).le
  have w := h.right_component (a := y) (b := b) ir e.symm.fits xu
  rw [eq] at w
  have p := (h.mixed_frozen ir xu frozen e).1
  exact ⟨fun z => p.trans (w.mp (e.symm.trans z h.fired ir)) h.toValid ir,
    fun z => e.trans (w.mpr (p.symm.trans z h.toValid ir)) h.fired ir⟩

/-- A price on a purely old edge cannot carry any fresh coordinate.
The old side of a mixed component need not be empty. -/
theorem new_ticket_has_member (ir : i < r) {l j : Fin K} (g : Word.Gap c u (t j))
    (e : Ticket (n+(u-c)) (fire M c u k H) i l t x) :
    ∃ a, c ≤ a ∧ a < u ∧ Joined (n+(u-c)) (fire M c u k H) i t x a := by
  obtain ⟨a,b,m,ab,bn,p,q,d⟩ := e
  refine ⟨a,g.1.trans (d.fits.2 j),?_,d⟩
  by_contra! ua
  obtain ⟨w,_,_,rfl⟩ := tail_old h.cu ua (ab.trans bn)
  obtain ⟨v,_,vn,rfl⟩ := tail_old h.cu (ua.trans ab.le) bn
  have wv := (old_strict c u).lt_iff_lt.mp ab
  rw [h.toValid.fire_old h.cu ir wv.le vn] at p
  cases z : M i w v using WithBot.recBotCoe with
  | bot => simp [z,Price.shift] at p
  | coe s =>
    simp only [z,Price.shift,WithBot.map_coe,WithBot.coe_eq_coe] at p
    rw [← q,← p] at g
    change c ≤ old c u (s (min j l)) ∧ old c u (s (min j l)) < u at g
    unfold old at g
    split at g <;> omega

end OmegaY.PTO.Table.Payment
#print axioms OmegaY.PTO.Table.Payment.mixed_classes
#print axioms OmegaY.PTO.Table.Payment.frozen_classes
#print axioms OmegaY.PTO.Table.Payment.new_ticket_has_member

