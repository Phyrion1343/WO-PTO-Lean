import OneYTruth.BareGap.Small
import OneYTruth.BareGap.Shell
import OneYTruth.Gap.Exact

/-! The usual two cases for internal constructibility. In the bounded
case the old head already admits a full one-dimensional scheme. In
the unbounded case we collect just the two first-block graphs. -/
namespace OmegaY.PTO.Gap.Thin.Bare
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function Readback
open Aux

namespace Shell
open SetTree.Build.Relative HeadClock HeadClock.OldDef HeadClock.NameEval
variable {K r m n : ℕ} {N R O : Type}
  [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K r m N R O} {D : SetTree.Arithmetic C.test C.sets}

omit [Nonempty N] [Nonempty R] in
theorem hc_formula (g : Plain C) : Class (B:=C) (@HC _ _ _ D) :=
  fun v => arithmetic g (hc_property v)

noncomputable def classHead (g : Plain C) (D : SetTree.Arithmetic C.test C.sets) :
    Tower.HeadClass C D where
  M := HC
  formula := hc_formula g
  trans _ u _ t := u.down t
  omega := omega_hc D
  model := head D

noncomputable def secondCopy (g : Plain C) {a b : SetTree.Obj D}
    (p : SecondCase.Data a b) : Aux.Copy p.head C D where
  j x := x.val.val
  injective := fun _ _ e => Subtype.ext (Subtype.ext e)
  faithful _ _ := Iff.rfl
  down z y l := ⟨SecondCase.copy _ _ ⟨z,HC.down y.property l⟩,rfl⟩
  omega := rfl
  range := by
    have e : Set.range (fun x : Old (SecondCase.rel a b) => x.val.val) = {x | HC x} := by
      ext x
      exact ⟨fun ⟨y,r⟩ => r ▸ y.property,fun t => ⟨SecondCase.copy _ _ ⟨x,t⟩,rfl⟩⟩
    rw [e]
    intro X Γ f v
    exact hc_formula (D := D) g v


theorem bounded_case (g : Plain C) {a : SetTree.Obj D} (h : First a)
    (hn : 0 < n) : Placed n C.test C.sets := by
  obtain ⟨b,l,e,_⟩ := h.boundary
  let p : SecondCase.Data a b := ⟨h,l,e⟩
  let B : HeadClock.OldDef.Base := ⟨_,_,p.head⟩
  obtain ⟨U,V,M,⟨P⟩⟩ := Schedule.promotes 0 B (SecondCase.Data.vl a b)
    (SecondCase.Data.choice a b) (SecondCase.Data.hc a b) p.no ((secondCopy g p).placement g)
    (p.solves 0 (Schedule.process 0 B) (Hist.Elementary.step (Schedule.elementary 0) B))
  exact Placed.of_model hn M P

theorem one_block (g : Joint.Normal C) : Placed 1 C.test C.sets := by
  obtain ⟨D⟩ := g.arithmetic
  rcases dichotomy D with h|⟨a,h⟩
  · let L := classHead g.plain D
    let e := L.copy (L.height g.plain)
    let m := L.faithful (L.height g.plain)
    let w : Subtype L.M := ⟨_,L.omega⟩
    let M : Ground (L.rel g.plain) :=
      ⟨L.head g.plain,iso_ac e m w (head_choice D),iso_hc e m (head_hc D) (L.tag _),
        iso_vl e m w (SetTree.Build.Relative.constructible D),L.noEnum g.plain h⟩
    exact ⟨_,_,M,one_of_collect M (log L g.plain) (graph L g.plain),
      ⟨(L.inside g.plain).placement g.plain⟩⟩
  exact bounded_case g.plain h (by decide)
end Shell

open Aux.Joint
theorem one_refute {Q : Declared.Order} (pr : proves (plus 1) Q) :
    Refute (baseTheory 0 0 0) (Aux.target Q.full) := by
  apply Aux.complete
  intro B t a
  letI := (lawful t).order
  have h := normalize t
  have v : (lawful t).norm.valid (F.numbers (inductionOn (indexOf Q.full.index))) := by
    intro f
    rw [Frame.challenge _ h.n,Frame.agreement _ h.n Q h.truth f]
    exact (Shell.one_block h).back pr
  exact Claim.neg.mp (a _ (List.mem_singleton_self _)) (((lawful t).valid _).mp v _)

#print axioms Shell.bounded_case
#print axioms one_refute
end OmegaY.PTO.Gap.Thin.Bare
