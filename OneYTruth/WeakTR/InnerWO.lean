import OneYTruth.WeakTR.InnerRank
import OneYTruth.WeakTR.Sound

/-! Recover the ambient well-ordering premise for the exact real-coded relation used by the recursion schema. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open Reduct

theorem graph_before [Nonempty N] [Nonempty R] [Nonempty O] {c}
    (s : Source.Model c B) (r : Real A) : Realized A (before B r.val) := by
  obtain ⟨f,a,u⟩ := test_graph s A Raw.fstIndex
  obtain ⟨g,b,v⟩ := test_graph s A Raw.sndIndex
  let P (x y : Obj A) := mem x (omega A) ∧ mem y (omega A) ∧
    ∃ z, mem z (obj A r.val) ∧ Graph.Entry (V A) f z x ∧ Graph.Entry (V A) g z y
  have d : Relative.Binary P := by
    intro X Γ x y h k
    have w := Relative.Term.const (Γ:=Γ) (omega_L A)
    refine (Relative.Def.mem h w).and ((Relative.Def.mem k w).and (Relative.exMem (.const r.property) ?_))
    intro Y Δ π m z t
    exact (Relative.Def.entry (.const a) t (h.comp m)).and (Relative.Def.entry (.const b) t (k.comp m))
  obtain ⟨p,l,_,e⟩ := Relative.relation d (omega_L A) (omega_L A) (fun _ _ t => ⟨t.1,t.2.1⟩)
  refine ⟨p,l,fun i j => (e _ _).trans ?_⟩
  constructor
  · rintro ⟨_,_,z,h,a,b⟩
    obtain ⟨k,rfl⟩ := (numbers _ _).mp (subset _ _ _ h)
    exact ⟨k,(u _ _).mp a,(v _ _).mp b,(bits _ _ _).mp h⟩
  rintro ⟨k,a,b,h⟩
  exact ⟨full _ _,full _ _,_,(bits _ _ _).mpr h,(u _ _).mpr a,(v _ _).mpr b⟩

abbrev Class (A : Numbers B) := N → Real A → Prop

def frame (A : Numbers B) {C : Type} (read : C → Class A) : Structure N (Real A) C where
  eqN := B.eqN
  test := B.test
  mem i r := B.mem i r.val
  eqO := Eq
  lt _ _ := False
  rel _ u x := read (u 0) (x.num 0) (x.real 0)

variable {C : Type} {read : C → Class A}

theorem inner_sets (read : C → Class A) : (frame A read).sets = InnerSet A := by
  funext p
  apply propext
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨_,r.property,bits A r.val⟩
  exact has_name

theorem absolute [Nonempty N] [Nonempty R] [Nonempty O] {c}
    (s : Source.Model c B) (d r : Real A) :
    InternalWO (frame A read) d r ↔ InternalWO B d.val r.val := by
  refine and_congr Iff.rfl ⟨?_,fun m x => m x.val⟩
  intro h
  have k : MinOn (InnerSet A) (fun i => mem (num A i) (obj A d.val)) (before B r.val) := by
    intro p g
    obtain ⟨x,rfl⟩ := has_name g
    simp only [bits]
    exact h x
  have u := lift_rank _ d.property (graph_before s r) (subset _ _) k
  simp only [MinOn,bits] at u
  exact fun x => u (B.read x) ⟨x,rfl⟩

theorem as_model [Nonempty N] [Nonempty R] [Nonempty O] [Nonempty C]
    {c} (s : Source.Model c B) (m : Source.Model true (frame A read))
    {P : Presentation} (p : proves true P) : Induct B.sets (B.test (indexOf P.index)) := by
  obtain ⟨a⟩ := m.arithmetic
  have h := Readback.minima a.model (m.induct p)
  rw [inner_sets] at h
  exact lift_test (A:=A) s _ h

#print axioms absolute
#print axioms as_model
end Inner

end OneY.WeakTR.Source
