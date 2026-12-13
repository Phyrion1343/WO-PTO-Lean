import OneYTruth.OmegaPTO.FairEmbedStep
import OneYTruth.OmegaPTO.FairOrder

/-!
# The continuous embedding in any band witness

The limit uses each permanent name at the stage of its own number.
Coherence of the chosen reflections proves this agrees with every
later stage and preserves all positive atoms.
-/
namespace OmegaY.PTO.Fair
open Keys Ordinal

universe u
variable {X : Type u} [LinearOrder X] {K r m n x y : Nat}

structure Family (W : Bands K (r+1) X) where
  f : Nat → Nat → X
  reads : ∀ m, Reads W (atTime K r m).n (atTime K r m).A (f m)
  coherent : ∀ m x, f (m+1) (old (event K r m).c (event K r m).u x) = f m x

theorem buildFamily (W : Bands K (r+1) X) : Nonempty (Family W) := by
  let St := fun m => {f : Nat → X // Reads W (atTime K r m).n (atTime K r m).A f}
  obtain ⟨e,h⟩ := seed_reads W
  have move (m : Nat) (a : St m) :
      ∃ b : St (m+1), ∀ x, b.val (old (event K r m).c (event K r m).u x) = a.val x := by
    obtain ⟨f,v,p⟩ := a.property.advance (atTime K r m).good (event K r m).ok.2.2.2
    exact ⟨⟨f,v⟩,p⟩
  let d : ∀ m, St m := Nat.rec (motive := St) ⟨e,h⟩ (fun m a => (move m a).choose)
  exact ⟨fun m => (d m).val,fun m => (d m).property,fun m => (move m (d m)).choose_spec⟩

namespace Family
variable {W : Bands K (r+1) X} (d : Family W)

noncomputable def atStage (m x : Nat) := d.f m ((atTime K r m).pos x)
noncomputable def value (x : Nat) := d.atStage x x

theorem later (l : m ≤ n) (h : x < (atTime K r m).n) : d.atStage n x = d.atStage m x := by
  induction l with
  | refl => rfl
  | @step n l ih =>
    have xn := h.trans_le ((width (K:=K) (r:=r)).monotone l)
    unfold atStage
    rw [next,(event K r n).position xn,d.coherent]
    exact ih

theorem agrees (h : x < (atTime K r m).n) : d.value x = d.atStage m x := by
  rcases le_total m x with l|l
  · exact d.later l h
  · exact (d.later l (born K r x)).symm

theorem inc (l : Lt K r x y) : d.value x < d.value y := by
  obtain ⟨m,a,b,t⟩ := l
  rw [d.agrees a,d.agrees b]
  exact (d.reads m).inc t ((atTime K r m).slot b)

theorem reflects {i : Nat} {q : Key K Nat} (e : (atTime K r m).Held i q x y) :
    W.R i (mapKey d.value q) (d.value x) (d.value y) := by
  obtain ⟨a,b,v,h⟩ := e
  have eq : mapKey d.value q = mapKey (d.f m) (mapKey (atTime K r m).pos q) := by
    funext j
    cases p : q j with
    | top => simp [mapKey,p]
    | coe z =>
      simp only [mapKey,Pi.toLex_apply,p,WithTop.map_coe]
      exact WithTop.coe_eq_coe.mpr (d.agrees (v j z p))
  rw [eq,d.agrees a,d.agrees b]
  exact (d.reads m).facts h

noncomputable def embedding : Lt K r ↪r ((· < ·) : X → X → Prop) where
  toFun := d.value
  inj' := by
    intro x y e
    rcases lt_total K r x y with h|h|h
    · exact ((d.inc h).ne e).elim
    · exact h
    · exact ((d.inc h).ne e.symm).elim
  map_rel_iff' := by
    intro x y
    refine ⟨fun e => ?_,d.inc⟩
    rcases lt_total K r x y with h|rfl|h
    · exact h
    · exact (lt_irrefl _ e).elim
    · exact ((d.inc h).not_gt e).elim

end Family

theorem embeds (W : Bands K (r+1) X) :
    Nonempty (Lt K r ↪r ((· < ·) : X → X → Prop)) := by
  obtain ⟨d⟩ := buildFamily W
  exact ⟨d.embedding⟩

instance ordered (K r : Nat) : IsWellOrder Nat (Lt K r) := by
  obtain ⟨X,o,w,c,⟨W⟩,_⟩ := (minimum K (r+1)).1
  obtain ⟨e⟩ := embeds W
  exact e.isWellOrder

theorem wellFounded (K r : Nat) : WellFounded (Lt K r) := (ordered K r).wf

theorem type_le_mu (K r : Nat) : type (Lt K r) ≤ mu K (r+1) := by
  obtain ⟨X,o,w,c,⟨W⟩,e⟩ := (minimum K (r+1)).1
  rw [← e]
  exact type_le_iff'.mpr (embeds W)

end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Family.reflects
#print axioms OmegaY.PTO.Fair.wellFounded
#print axioms OmegaY.PTO.Fair.type_le_mu

