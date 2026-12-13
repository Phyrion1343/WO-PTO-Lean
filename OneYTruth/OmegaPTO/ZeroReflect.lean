import OneYTruth.OmegaPTO.ZeroPaths

namespace OmegaY.PTO.Zero
open scoped Classical
variable {X : Type} [LinearOrder X] {r i j n : Nat} {W : Bands 0 r X}
    {f : Fin n → X} {u z : X}

def Reflects (W : Bands 0 r X) (i : Nat) (u z : X) (f g : Fin n → X) : Prop :=
  StrictMono g ∧ (∀ a, g a < z) ∧ (∀ a, f a < z → g a = f a) ∧
  (∀ j a b, Trail W j (f a) (f b) → Trail W j (g a) (g b)) ∧
  (∀ j a, j < i → Trail W j (f a) u → Trail W j (g a) z)

theorem reflect_edge (p : Edge W i z u) (inc : StrictMono f) (bd : ∀ a, f a < u) :
    ∃ g, Reflects W i u z f g := by
  have zu := (W.valid p).2.2
  obtain ⟨S,fin,h,zS,inS,keep⟩ := supports bd zu W i
  letI := fin.fintype
  let e := Fintype.orderIsoFinOfCardEq S rfl
  let F (a) := (e a).val
  let c := e.symm ⟨z,zS⟩
  have fc : F c = z := congrArg Subtype.val (e.apply_symm_apply _)
  have fs : StrictMono F := fun _ _ l => e.strictMono l
  have fb (a) := h _ (e a).property
  obtain ⟨G,gs,gb,freeze,inn,last⟩ :=
    W.reflect F c fs fb (show W.R i (high 0 X) (F c) u by rw [fc]; exact p)
  let φ (x : X) := if a : x ∈ S then G (e.symm ⟨x,a⟩) else z
  have out : φ u = z := dif_neg (fun a => (lt_irrefl u) (h u a))
  have read (a) : φ (F a) = G a := by
    rw [show φ (F a) = G (e.symm (e a)) from dif_pos (e a).property, e.symm_apply_apply]
  have cov {x} (a : x ∈ S) : ∃ t, F t = x :=
    ⟨e.symm ⟨x,a⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have tr : Transfers W u S φ i := by
    intro j a b ha hb l
    obtain ⟨v,rfl⟩ := cov ha
    rw [read]
    rcases hb with s|⟨rfl,lt⟩
    · obtain ⟨w,rfl⟩ := cov s
      rw [read]
      exact inn j (fun _ => none) v w l
    · rw [out,← fc]
      exact last j (fun _ => none) v (.inl lt) l
  obtain ⟨a,b⟩ := keep φ tr
  rw [out] at b
  refine ⟨φ ∘ f,?_,?_,?_,a,b⟩
  · intro v w l
    have lt := inc l
    obtain ⟨s,hs⟩ := cov (inS v)
    obtain ⟨t,ht⟩ := cov (inS w)
    simp only [Function.comp_apply,← hs,← ht,read]
    exact gs (fs.lt_iff_lt.mp (hs.trans_lt (lt.trans_eq ht.symm)))
  · intro v
    obtain ⟨s,hs⟩ := cov (inS v)
    rw [Function.comp_apply,← hs,read]
    exact (gb s).trans_eq fc
  · intro v l
    obtain ⟨s,hs⟩ := cov (inS v)
    rw [Function.comp_apply,← hs,read]
    exact freeze s (fs.lt_iff_lt.mp (hs.trans_lt (l.trans_eq fc.symm)))

/-- Work backwards from the last edge of the controlling path.
Intermediate cuts may lie outside the original tuple. -/
theorem reflect_path (p : Trail W i z u) (inc : StrictMono f) (bd : ∀ a, f a < u) :
    ∃ g, Reflects W i u z f g := by
  induction p generalizing f with
  | single a => exact reflect_edge a inc bd
  | tail p a ih =>
    obtain ⟨g,s,b,l,q,t⟩ := reflect_edge a inc bd
    obtain ⟨v,m,h,k,e,d⟩ := ih s b
    refine ⟨v,m,h,?_,fun j x y h => e _ _ _ (q _ _ _ h),
      fun j x r h => d _ _ r (t _ _ r h)⟩
    intro x lt
    have eq := l x (lt.trans (limits p).2)
    exact (k x (eq.trans_lt lt)).trans eq

end OmegaY.PTO.Zero
#print axioms OmegaY.PTO.Zero.reflect_path

