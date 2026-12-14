import OneYTruth.Gap.Declared

/-! Reading an arbitrary declared domain through the same background collapse. -/
namespace OmegaY.PTO.Gap.Declared
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Second.Formula Descent Readback Geo Ordinal
open Nat.Partrec (Code)
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
  {d : Option ℕ} {r : ℕ}


theorem admissible [LinearOrder N] [Zero N] (R : RawModel W) :
    Bin R.M (padded W d r) := by
  have dom {f} (hf : Fn R.M f) : Ad R.M (fun i => inside W d (f i)) := by
    cases d with
    | none => exact (hf.eq hf).of_eq fun _ => by simp [inside]
    | some s => exact R.relation s hf hf
  intro f g hf hg
  have u := (dom hf).neg.and ((dom hg).neg.and (R.relation lessIndex hf hg))
  have v := (dom hg).and ((dom hf).imp (R.relation r hf hg))
  exact (u.neg.imp v).of_eq fun i => by
    simp only [padded]
    tauto

theorem padded_code [Nonempty N] (m : ModelOf paBase W D) (d : Option ℕ) (r : ℕ) :
    ∃ A, D A ∧ ∀ x y, At W A x y ↔ padded W d r x y := by
  obtain ⟨P,hP⟩ := m.existsSet
  obtain ⟨O,ord,z,s,p,_⟩ := m.pa
  obtain ⟨ord',zero',R,eq⟩ := RawModel.of_raw O ord z s p (m.ti_with hP)
  let A := fun t => padded W d r (R.M.left t) (R.M.right t)
  have a : Ad R.M A := admissible (d := d) (r := r) R R.M.left_fn R.M.right_fn
  rw [Ad,eq] at a
  refine ⟨A,m.closed hP a,fun x y => ?_⟩
  rw [Descent.read R]
  simp only [A,R.M.fst,R.M.snd]

variable {U : Type} {V : ℕ → U → U → Prop} (T : Tower W D V)

theorem inside_map (d : Option ℕ) (x : N) :
    inside (Reduct.Tests V) d (T.e x) ↔ inside W d x := by
  cases d with
  | none => rfl
  | some j => exact T.tests _ _ _

include T in
theorem head [Nonempty N] (d : Option ℕ) (r : ℕ)
    (h : Valid (Reduct.Tests V) (Reduct.Reals V) (declaredWO d r)) :
    IsStrictTotalOrder N (padded W d r) ∧ Induct T.small (padded W d r) := by
  obtain ⟨A,a⟩ := T.head.existsSet
  let x := Classical.arbitrary N
  have v := h (fun _ => T.e x) (fun _ => A ∘ T.e.symm) (fun _ => T.old _ a)
  have lin := (Thin.move (D := T.small) T.e T.tests (linearWithin d r)
    (by cases d <;> simp [linearWithin,edge,domain,imp,Formula.all,firstOrder])
    (fun _ => x) (fun _ => A) (fun _ => A ∘ T.e.symm)).mpr v.1
  have full : (declaredWO d r).Real W T.small (fun _ => x) (fun _ => A) := by
    refine ⟨lin,?_⟩
    have no : (descending d r).neg.Real (Reduct.Tests V) (Reduct.Reals V)
        (fun _ => T.e x) (fun _ => A ∘ T.e.symm) := v.2
    rw [Real,descending_real] at no ⊢
    rintro ⟨Q,q,g⟩
    refine no ⟨_,T.old _ q,T.path ?_ _ g⟩
    exact fun i j l => ⟨(inside_map T _ _).mpr l.1,(inside_map T _ _).mpr l.2.1,
        (T.tests _ _ _).mpr l.2.2⟩
  obtain ⟨ord,ti⟩ := (declared_real T.head _ _).mp full
  exact ⟨linear T.head.pa.choose_spec.1 ord,induction T.head ti⟩

include T in
theorem back [Nonempty N] (d : Option ℕ) (r : ℕ)
    (h : Valid (Reduct.Tests V) (Reduct.Reals V) (declaredWO d r)) :
    Induct D (padded W d r) := by
  obtain ⟨lin,ti⟩ := head T d r h
  obtain ⟨C,hC,test⟩ := padded_code T.head d r
  have eq : At W C = padded W d r := funext fun x => funext fun y => propext (test x y)
  have solve := T.collapse C hC
  rw [eq] at solve
  obtain ⟨k⟩ := solve (minima T.head ti) (extensional lin)
  exact T.inc.lift k T.source

#print axioms back

end OmegaY.PTO.Gap.Declared
