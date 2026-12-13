import OneYTruth.OmegaPTO.RowReady

/-! Coefficient maxima and the strict common-target comparison of
saturated paths. All statements use native frames and genuine legs. -/
namespace OmegaY.PTO
open Geometry Geometry.Frame

structure Peak (F : Frame) (d : Nat) (x : Fin F.width) (a : Row) : Prop where
  occurs : Occurs F x a
  max : ∀ b, Occurs F x b → Stem d a b → b.coeff d ≤ a.coeff d

def Saturates (F : Frame) (d : Nat) (a : Row) (x y : Fin F.width) : Prop :=
  Peak F d x a ∧ Path F (Row.bump a d) x y

variable {F : Frame} {x y z : Fin F.width} {d : Nat} {a b c : Row}

theorem Occurs.one (h : Occurs F x a) (o : F.Ordered) : (1 : Row) ≤ a := by
  obtain ⟨_,_,r,rfl⟩ := h
  exact one_le_height o r

theorem Occurs.ready (h : Occurs F x a) (n : F.Normal) :
    Ready F (Row.bump a d) x :=
  (ready_iff n (h.one n.toOrdered)).mpr ⟨a,h,fun _ _ => rfl,le_rfl⟩

theorem Occurs.peak (h : Occurs F x a) (d : Nat) :
    ∃ b, Peak F d x b ∧ Stem d a b := by
  classical
  let s := Finset.univ.filter (fun u : F.Node => u.1 = x ∧ Real u ∧ Stem d a (F.height u))
  obtain ⟨v,cv,rv,rfl⟩ := h
  have hv : v ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,cv,rv,fun _ _ => rfl⟩
  obtain ⟨u,hu,mx⟩ := s.exists_max_image (fun u => (F.height u).coeff d) ⟨_,hv⟩
  obtain ⟨_,cu,ru,su⟩ := Finset.mem_filter.mp hu
  refine ⟨_,⟨⟨u,cu,ru,rfl⟩,?_⟩,su⟩
  rintro _ ⟨w,cw,rw',rfl⟩ sw
  exact mx w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cw,rw',su.trans sw⟩)

theorem Peak.ready_iff_le (p : Peak F d x a) (s : Stem d b a) (n : F.Normal)
    (one : (1 : Row) ≤ b) :
    Ready F (Row.bump b d) x ↔ b.coeff d ≤ a.coeff d := by
  rw [ready_iff n one]
  constructor
  · rintro ⟨c,oc,t,l⟩
    exact l.trans (p.max _ oc (s.symm.trans t))
  · exact fun l => ⟨a,p.occurs,s,l⟩

theorem Peak.missing (p : Peak F d x a) : ¬ Occurs F x (Row.bump a d) := by
  intro h
  have e := p.max _ h (stem_bump _ _).symm
  rw [Row.coeff_bump_at] at e
  omega

theorem Saturates.less (h : Saturates F d a x y) (n : F.Normal)
    (q : Peak F d y b) (s : Stem d a b) : a.coeff d < b.coeff d := by
  have l := q.max _ (h.2.occurs n) (s.symm.trans (stem_bump _ _).symm)
  rw [Row.coeff_bump_at] at l
  exact l

theorem Saturates.common (h : Saturates F d a x z) (k : Saturates F d b y z)
    (n : F.Normal) (s : Stem d a b) (l : x < y) :
    a.coeff d < b.coeff d ∧ Saturates F d a x y := by
  have less : a.coeff d < b.coeff d := by
    by_contra! le
    have ready := (h.1.ready_iff_le s.symm n (k.1.occurs.one n.toOrdered)).mpr le
    have alt : Path F (Row.bump b d) x z := by
      rcases lt_or_eq_of_le le with t|e
      · exact h.2.descend n ready (s.symm.bump_lt t)
      · rw [s.symm.bump_eq e]
        exact h.2
    exact k.1.missing ((alt.suffix k.2 n l).occurs n)
  have ready := (k.1.ready_iff_le s n (h.1.occurs.one n.toOrdered)).mpr less.le
  exact ⟨less,h.1,h.2.suffix (k.2.descend n ready (s.bump_lt less)) n l⟩

theorem Saturates.trans (h : Saturates F d a x y) (k : Saturates F d b y z)
    (n : F.Normal) (s : Stem d a b) : Saturates F d a x z := by
  have lt := h.less n k.1 s
  exact ⟨h.1,h.2.trans (k.2.descend n (h.2.ready n).2 (s.bump_lt lt))⟩

end OmegaY.PTO
#print axioms OmegaY.PTO.Saturates.common
#print axioms OmegaY.PTO.Saturates.trans

