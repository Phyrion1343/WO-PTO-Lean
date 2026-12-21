import OneYTruth.WeakTR.Spectrum
import OneYTruth.WeakTR.Forget
import OneYTruth.BareGap.First
import OneYTruth.BareGap.Lower

/-! Recover the first positive bare block. No choice and no recursion
instances are needed in this part. Neither the model nor the WO proof
assumes any additional true arithmetic sentences. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Shell
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback Aux
open SetTree.Build.Relative HeadClock HeadClock.OldDef HeadClock.NameEval
variable {K r m : ℕ} {N R O : Type}
  [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r m N R O}

theorem first_of_plain (g : Plain C) (D : SetTree.Arithmetic C.test C.sets) :
    Placed 1 C.test C.sets := by
  rcases dichotomy D with h|⟨a,h⟩
  · let L := classHead g D
    let e := L.copy (L.height g)
    let m := L.faithful (L.height g)
    let w : Subtype L.M := ⟨_,L.omega⟩
    let M : Ground (L.rel g) :=
      ⟨L.head g,iso_ac e m w (head_choice D),iso_hc e m (head_hc D) (L.tag _),
        iso_vl e m w (SetTree.Build.Relative.constructible D),L.noEnum g h⟩
    exact ⟨_,_,M,one_of_collect M (log L g) (graph L g),
      ⟨(L.inside g).placement g⟩⟩
  exact bounded_case g h (by decide)
end OmegaY.PTO.Gap.Thin.Bare.Shell

namespace OneY.WeakTR.Source
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.Thin
variable {c : Bool}

theorem placement {N R C : Type} [Nonempty N] [Nonempty R] [Nonempty C]
    {B : Structure N R C} (s : Model c B) : Bare.Placed 1 B.test B.sets := by
  obtain ⟨D⟩ := s.arithmetic
  exact Bare.Shell.first_of_plain (C:=reduct B) (Model.plain B s) D

theorem first_transfer {P : Presentation}
    (d : Bare.proves (Bare.minus 1) (Declared.ofFull P)) : proves c P := by
  apply prove
  intro N R C _ _ _ B s
  have h := (placement s).back (Bare.lift_proof d)
  change Induct B.sets (Declared.padded B.test none (indexOf P.index)) at h
  have e : Declared.padded B.test none (indexOf P.index) = B.test (indexOf P.index) := by
    funext x y
    simp [Declared.padded,Descent.inside]
  exact e ▸ h

theorem first_bound : seedRank 2 ≤ pto c := by
  apply (Bare.tree_lub (n:=1) (by decide)).2
  rintro _ ⟨m,rfl⟩
  obtain ⟨P,ns,e,l⟩ := Bare.fast (n:=1) (by decide) m
  obtain ⟨T,_,p,t⟩ := Bare.guarded ns
    (Bare.lift_padded (n:=1) (by decide) m e (Bare.local_tree 0 m))
  exact l.trans (t.trans (otp_le (first_transfer p)))

#print axioms first_bound

end OneY.WeakTR.Source
