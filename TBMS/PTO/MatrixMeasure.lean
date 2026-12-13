import TBMS.PTO.Transport
import YesMetaZFC.BMS.SeedRepresentation

/-! A direct rank comparison for the BMS formalization. Reflecting at
level h gives a seed of height h with the same bound E for every h.
Each expansion keeps the chosen finite truncation of the frame. -/
namespace TBMS.PTO.Static
open YesMetaZFC.BMS StabilityFrame
noncomputable section

variable {X : Type} [LinearOrder X] [WellFoundedLT X]
  (W : Static (· < ·) ((· < ·) : X → X → Prop))

def measured (A : ValidArray) (b : X) :=
  ∃ h : Nat, ∃ f : W.rep (fun i : Fin h => i.val) A, f.BoundedBy b

theorem measure_seed (h : Nat) : W.measured (validSeed h) W.E := by
  obtain ⟨g,_,l,_,_,v⟩ := W.reflect (fun _ : Fin 1 => W.p) 0 (Finset.range h)
    (fun a b t => (t.ne (Subsingleton.elim a b)).elim)
    (fun _ => W.lt) (W.initial h)
  let D : SeedStabilityData (W.frame (fun i : Fin h => i.val) wellFounded_lt) h :=
    { lower := g 0
      upper := W.p
      bound := W.E
      lower_lt_upper := l 0
      upper_lt_bound := W.lt
      lower_stableLt_upper := fun i ih =>
        ⟨ih,v i (Finset.mem_range.mpr ih) ih 0 (W.initial i)⟩ }
  exact ⟨h,D.representation,D.representation_boundedBy (fun a b => lt_trans a b)⟩

variable {A B : ValidArray} {b : X}

theorem measure_step (p : W.measured A b) (t : Step B A) :
    ∃ a : X, a < b ∧ W.measured B a := by
  obtain ⟨h,f,hf⟩ := p
  obtain ⟨⟨n,rfl⟩,neq⟩ := t
  let q := fun i : Fin h => i.val
  let F := W.frame q wellFounded_lt
  have mono : ∀ ⦃a b⦄, a < b → q a < q b := fun _ _ l => l
  have ord : ∀ {a b c : X}, F.lt a b → F.lt b c → F.lt a c := fun x y => lt_trans x y
  have path : ∀ {j a b c}, F.stableLt j a b → F.stableLt j b c → F.stableLt j a c :=
    fun x y => ⟨x.choose,W.trans x.choose_spec y.choose_spec⟩
  obtain ⟨a,l,g,t⟩ := ExpansionReflectionState.expand_bounded
    (W.reflection q mono wellFounded_lt) (W.finite q wellFounded_lt) ord path n f hf neq
  exact ⟨a,l,h,g,t⟩

theorem measured_generated (h : Generated A) : ∃ a : X, a ≤ W.E ∧ W.measured A a := by
  induction h with
  | seed n => exact ⟨W.E,le_rfl,W.measure_seed n⟩
  | @expand A h n ih =>
    by_cases t : A.expand n = A
    · rwa [t]
    obtain ⟨a,l,f⟩ := ih
    obtain ⟨u,k,g⟩ := W.measure_step f ⟨⟨n,rfl⟩,t⟩
    exact ⟨u,k.le.trans l,g⟩

theorem accessible_measured (p : W.measured A b) : Acc Step A := by
  have wf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  induction b using wf.induction generalizing A with
  | h b ih =>
    constructor
    intro B t
    obtain ⟨a,l,v⟩ := W.measure_step p t
    exact ih a l v

include W in
theorem accessible_generated (h : Generated A) : Acc Step A := by
  obtain ⟨_,_,p⟩ := W.measured_generated h
  exact W.accessible_measured p

end
end TBMS.PTO.Static
#print axioms TBMS.PTO.Static.measured_generated
#print axioms TBMS.PTO.Static.accessible_generated
