import TBMS.PTO.Levels
import TBMS.ReflectionDescent

/-! The static finite reflection principle supplies Hunter's witness. -/
namespace TBMS.PTO.Static
open YesMetaZFC.BMS
noncomputable section

variable {X : Type} [LinearOrder X] {L : Nat → Nat → Prop}
  (W : Static L ((· < ·) : X → X → Prop)) {m : Nat}

def frame (q : Fin m → Nat) (wf : WellFounded ((· < ·) : X → X → Prop)) :
    StabilityFrame X where
  lt := (· < ·)
  stableLt j a b := ∃ hj : j < m, W.edge (q ⟨j,hj⟩) a b
  lt_wellFounded := wf
  stableLt_lt := fun ⟨_,h⟩ => W.valid h

theorem finite (q : Fin m → Nat) (wf : WellFounded ((· < ·) : X → X → Prop)) :
    (W.frame q wf).FiniteLevelSupport := fun _ _ => ⟨m,fun _ h => h.choose⟩

theorem reflection (q : Fin m → Nat) (mono : ∀ ⦃a b⦄, a < b → L (q a) (q b))
    (wf : WellFounded ((· < ·) : X → X → Prop)) :
    (W.frame q wf).FiniteReflectionPrinciple := by
  classical
  intro l u d
  let S : Finset X := {d.lowerBound} ∪ Finset.univ.image d.lower ∪ Finset.univ.image d.upper
  have mem (x : X) : x ∈ S ↔ x = d.lowerBound ∨ (∃ i, d.lower i = x) ∨ ∃ i, d.upper i = x := by
    simp [S,or_assoc]
  let c : S := ⟨d.lowerBound,(mem _).mpr (.inl rfl)⟩
  let a (i : Fin l) : S := ⟨d.lower i,(mem _).mpr (.inr (.inl ⟨i,rfl⟩))⟩
  let b (i : Fin u) : S := ⟨d.upper i,(mem _).mpr (.inr (.inr ⟨i,rfl⟩))⟩
  let e := S.orderIsoOfFin rfl
  let f (i : Fin S.card) := (e i).val
  have read (t : S) : f (e.symm t) = t.val := congrArg Subtype.val (e.apply_symm_apply t)
  have low (i) : a i < c := d.lower_lt_lowerBound i
  have up (i) : c ≤ b i := by
    rcases d.lowerBound_le_upper i with h|h
    · exact le_of_lt h
    · exact (show d.lowerBound = d.upper i from h).le
  obtain ⟨hθ,ctrl⟩ := d.lowerBound_stableLt_upperBound
  have bound (x : S) : x.val < d.upperBound := by
    obtain ⟨x,hx⟩ := x
    rcases (mem x).mp hx with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact W.valid ctrl
    · exact (show d.lower i < d.lowerBound from low i).trans (W.valid ctrl)
    · exact d.upper_lt_upperBound i
  obtain ⟨g,inc,small,fixed,internal,top⟩ := W.reflect f (e.symm c) (θ:=q ⟨_,hθ⟩)
    (u:=d.upperBound) (Finset.univ.image q) (fun _ _ h => e.strictMono h)
    (fun i => bound (e i)) (by rw [read]; exact ctrl)
  rw [read] at small top
  have fix (i) : g (e.symm (a i)) = d.lower i :=
    (fixed _ (e.symm.strictMono (low i))).trans (read _)
  have keep (j : Fin m) (x y : S) (h : W.edge (q j) x.val y.val) :
      W.edge (q j) (g (e.symm x)) (g (e.symm y)) :=
    internal _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) _ _ (by rw [read,read]; exact h)
  refine ⟨⟨fun i => g (e.symm (b i)),?_,fun _ => small _,?_,?_,?_,?_⟩⟩
  · intro i j
    change d.lower i < g _
    rw [← fix]
    exact inc _ _ (e.symm.strictMono ((low i).trans_le (up j)))
  · rintro i j k ⟨hk,h⟩
    exact ⟨hk,by simpa only [fix] using keep ⟨k,hk⟩ (a i) (b j) h⟩
  · intro i j h
    exact inc _ _ (e.symm.strictMono (show b i < b j from h))
  · rintro i j k ⟨hk,h⟩
    exact ⟨hk,keep ⟨k,hk⟩ (b i) (b j) h⟩
  · rintro i k l ⟨hk,h⟩
    exact ⟨hk,top _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨k,hk⟩)) (mono l)
      (e.symm (b i)) (by rw [read]; exact h)⟩

end
end TBMS.PTO.Static

