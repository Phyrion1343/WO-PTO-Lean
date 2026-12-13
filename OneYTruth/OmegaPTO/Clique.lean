import OneYTruth.OmegaPTO.Bands

/-! Reflection at the spare band builds arbitrary finite complete graphs
below the common left endpoint. This also supplies the frozen prefix. -/
namespace OmegaY.PTO
open Keys
universe u
variable {X : Type u} [LinearOrder X] {K r n : Nat}

theorem append_strict {h : Fin r → X} {f : Fin n → X}
    (a : StrictMono h) (b : StrictMono f) (c : ∀ i j, h i < f j) :
    StrictMono (Fin.append h f) := by
  intro i j e
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] <;> simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at e
  · apply a; omega
  · apply c
  · omega
  · apply b; omega

theorem Bands.complete_prefix (W : Bands K (r+1) X) (n : Nat) :
    ∃ h : Fin n → X, StrictMono h ∧ (∀ a, h a < W.p) ∧
      (∀ i, i < r → ∀ a, W.R i (high K X) (h a) W.p) ∧
      (∀ i, i < r → ∀ a z, a < z → W.R i (high K X) (h a) (h z)) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨h,hs,hp,hi,hh⟩ := ih
    let f := Fin.append h (fun _ : Fin 1 => W.p)
    let c : Fin (n + 1) := Fin.natAdd n 0
    have e : f c = W.p := Fin.append_right _ _ _
    have fs : StrictMono f := append_strict hs
      (fun a b t => (t.ne (Subsingleton.elim a b)).elim) (fun i _ => hp i)
    have b (i) : f i < W.E := by
      cases i using Fin.addCases
      · simp only [f,Fin.append_left]; exact (hp _).trans W.lt
      · simp only [f,Fin.append_right]; exact W.lt
    have ctrl : W.R r (high K X) (f c) W.E := by rw [e]; exact W.initial _ (by omega)
    obtain ⟨g,m,gb,fix,inside,ends⟩ := W.reflect f c fs b ctrl
    have left (i : Fin n) : g (i.castAdd 1) = h i :=
      (fix _ (by exact (show i.val < n + 0 by omega))).trans (Fin.append_left _ _ _)
    have last (i) (l : i < r) : W.R i (high K X) (g c) W.p := by
      rw [← e]
      apply ends i (fun _ => none) c (.inl l)
      rw [e]
      exact W.initial _ (by omega)
    refine ⟨g,m,fun i => (gb i).trans_eq e,?_,?_⟩
    · intro i l a
      cases a using Fin.addCases with
      | left a => rw [left]; exact hi _ l _
      | right a => rw [Subsingleton.elim a 0]; exact last i l
    · intro i l a z az
      cases a using Fin.addCases <;> cases z using Fin.addCases <;> simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at az
      · rw [left,left]; exact hh _ l _ _ (by omega)
      · apply inside i (fun _ => none)
        simp only [f,Fin.append_left,Fin.append_right]
        exact hi _ l _
      · omega
      · omega

theorem Bands.clique (W : Bands K (r+1) X) (n : Nat) :
    ∃ f : Fin n → X, StrictMono f ∧ (∀ c, f c < W.E) ∧
      ∀ a b, a < b → ∀ i, i < r → W.R i (high K X) (f a) (f b) := by
  obtain ⟨f,s,h,_,a⟩ := W.complete_prefix n
  exact ⟨f,s,fun i => (h i).trans W.lt,fun i j ij k l => a k l i j ij⟩

end OmegaY.PTO
#print axioms OmegaY.PTO.Bands.clique