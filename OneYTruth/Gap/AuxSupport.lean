import OneYTruth.Gap.AuxProof

/-! Ground formulas use only finitely many names. In particular a
single assumption in an arbitrary assignment is an instance in a
finite environment. This does not assume a finite interpretation of
the ordinal, real or number sort. -/
namespace OmegaY.PTO.Gap.Aux
open Function
variable {K r m : ℕ}

namespace Atom
def slots : Atom K r m → Finset ℕ
  | .bot => ∅
  | .numEq x y | .test _ x y | .mem x y | .same x y | .below x y => {x,y}
  | .legal u => Finset.univ.image u
  | .past u t => Finset.univ.image u ∪ Finset.univ.image t
  | .call _ u a => Finset.univ.image u ∪ Finset.univ.image a.num ∪
      Finset.univ.image a.real ∪ Finset.univ.image a.ord

def Agree (v w : Names) (s : Finset ℕ) := ∀ i ∈ s,
  v.num i = w.num i ∧ v.real i = w.real i ∧ v.ord i = w.ord i

theorem Agree.mono {v w : Names} {s t : Finset ℕ} (h : Agree v w s) (l : t ⊆ s) :
    Agree v w t := fun i m => h i (l m)

theorem Agree.put {v w : Names} {s : Finset ℕ} (h : Agree v w s) (k : Kind) (x y : ℕ) :
    Agree (v.write k x y) (w.write k x y) s := by
  intro i hi
  obtain ⟨a,b,c⟩ := h i hi
  cases k <;> simp [Val.write,update_apply,a,b,c]

theorem ground_agree {v w : Names} (a : Atom K r m) (h : Agree v w a.slots) :
    a.ground v = a.ground w := by
  have f {d : ℕ} (u : Fin d → ℕ) (hu : Finset.univ.image u ⊆ a.slots) :
      v.num ∘ u = w.num ∘ u ∧ v.real ∘ u = w.real ∘ u ∧ v.ord ∘ u = w.ord ∘ u := by
    have g (i : Fin d) := h (u i) (hu (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact ⟨funext fun i => (g i).1,funext fun i => (g i).2.1,funext fun i => (g i).2.2⟩
  cases a with
  | bot => rfl
  | legal u => rw [ground,ground,(f u Finset.Subset.rfl).2.2]
  | past u t =>
    rw [ground,ground,(f u (Finset.subset_union_left)).2.2,
      (f t Finset.subset_union_right).2.2]
  | call i u a =>
    have au := f u (by unfold slots; exact (Finset.subset_union_left.trans
      Finset.subset_union_left).trans Finset.subset_union_left)
    have an := f a.num (by unfold slots; exact (Finset.subset_union_right.trans
      Finset.subset_union_left).trans Finset.subset_union_left)
    have ar := f a.real (by unfold slots; exact Finset.subset_union_right.trans Finset.subset_union_left)
    have ao := f a.ord Finset.subset_union_right
    simp only [ground,Val.arg,au.2.2,an.1,ar.2.1,ao.2.2]
  | numEq x y | test _ x y | mem x y | same x y | below x y =>
    obtain ⟨l,j,k⟩ := h x (by simp [slots])
    obtain ⟨l',j',k'⟩ := h y (by simp [slots])
    simp_all only [ground]

theorem identity (a : Atom K r m) : a.ground Val.ident = a := by cases a <;> rfl

end Atom

namespace Env
noncomputable def take (v : Names) (s : Finset ℕ) : Env := fun k =>
  Finsupp.onFinset s (fun i => if i ∈ s then v.value k i else 0) (by
    intro i h
    by_contra n
    exact h (if_neg n))

theorem taken (v : Names) (s : Finset ℕ) : Atom.Agree (read (take v s)) v s := by
  intro i m
  simp [read,take,m,Val.value]

noncomputable def capture (a : Atom K r m) := take Val.ident a.slots

theorem captured (a : Atom K r m) : a.ground (read (capture a)) = a :=
  (a.ground_agree (taken _ _)).trans a.identity

end Env

namespace F
def slots : F K r m → Finset ℕ
  | .atom a => a.slots
  | .imp p q => p.slots ∪ q.slots
  | .all _ _ p => p.slots

theorem agrees (B : Named K r m) {v w : Names} (p : F K r m) (h : Atom.Agree v w p.slots) :
    B.holds v p ↔ B.holds w p := by
  induction p generalizing v w with
  | atom a =>
    exact ((a.realize B Val.ident v).symm.trans (by rw [a.ground_agree h])).trans
      (a.realize B Val.ident w)
  | imp p q l r =>
    rw [Frame.holds,Frame.holds,l (h.mono Finset.subset_union_left),
      r (h.mono Finset.subset_union_right)]
  | all k x p ih =>
    rw [Frame.all_names,Frame.all_names]
    exact forall_congr' fun y => ih (h.put k x y)

theorem valid_finite (B : Named K r m) (p : F K r m) :
    B.valid p ↔ ∀ σ : Env, B.holds (Env.read σ) p :=
  ⟨fun b _ => b _, fun h v => (p.agrees B (Env.taken v _)).mp (h _)⟩

end F

def pull (B : Named K r m) (v : Names) : Named K r m where
  eqN i j := B.eqN (v.num i) (v.num j)
  test t i j := B.test t (v.num i) (v.num j)
  mem i j := B.mem (v.num i) (v.real j)
  eqO i j := B.eqO (v.ord i) (v.ord j)
  lt i j := B.lt (v.ord i) (v.ord j)
  rel i u a := B.rel i (v.ord ∘ u) (v.arg a)

theorem pulled (B : Named K r m) (v w : Names) (a : Atom K r m) :
    (pull B v).atom w a ↔ B.atom (v.subst w) a := by cases a <;> rfl

#print axioms F.valid_finite
end OmegaY.PTO.Gap.Aux
