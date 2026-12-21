import OneYTruth.WeakTR.PointCode

/-! Choose a real name for each object in a countable family. The relation may depend on any fixed class parameters. -/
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

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem rename (e : B.read U = B.read V) (p : Presents A U x) : Presents A V x := by
  obtain ⟨i,T,⟨a,b⟩,h⟩ := p
  have q (i j) : before B V i j ↔ before B U i j := by
    rw [before_iff A,before_iff A]
    exact Iff.of_eq (congrFun e.symm _)
  exact ⟨i,T,⟨fun _ => (q _ _).trans (a _),fun _ => (q _ _).trans (b _)⟩,h⟩

def slice (B : Structure N R O) (L : R) (i : N) (U : R) :=
  ∀ j, before B L i j ↔ B.mem j U

omit s in
theorem slice_def {p : X → R} (g : Term Γ.real p) (h : Term Γ.num n) (k : Term Γ.real v) :
    Defined B Γ (fun x => slice B (p x) (n x) (v x)) := by
  refine Defined.allN ?_
  intro Y Δ π m j l
  exact (Defined.before_def (m.real g) (m.num h) l).iff (Defined.mem l (m.real k))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem slice.unique {n : N} (a : slice B W n U) (b : slice B W n V) :
    B.read U = B.read V := funext fun j => propext ((a j).symm.trans (b j))

theorem by_number (A : Numbers B) {P : N → R → Prop}
    (d : ∀ {X : Type} {Γ : Ctx N R O X} {i : X → N} {r : X → R},
      Term Γ.num i → Term Γ.real r → Defined B Γ (fun x => P (i x) (r x)))
    (k : ∀ i, ∃ r, P i r) :
    ∃ L f, Sequence B L f ∧ ∀ i, P i (f i) := by
  obtain ⟨c,G,g⟩ := s.selector
  have a : Defined B (two N R O) (fun x => First B G c (P x.1) x.2) := by
    have u : Term (two N R O).num Prod.fst := .inl rfl
    exact Defined.first G c (p:=fun x => P x.1) (.inl rfl) fun _ m _ h => d (m.num u) h
  obtain ⟨E,e⟩ := Defined.collect (p:=fun i => First B G c (P i)) a s
  have p : ∀ i, Single B E i := by
    intro i
    obtain ⟨U,t⟩ := g.select s (p:=P i) (d (Term.const _) (.inl rfl)) (k i)
    exact ⟨⟨_,(e i U).mpr t⟩,fun _ _ a b => g.unique ((e i _).mp a) ((e i _).mp b)⟩
  obtain ⟨L,f,w,h⟩ := single_code s A p
  exact ⟨L,f,w,fun i => ((e i _).mp (h i)).1⟩

def names (A : Numbers B) (U : R) (i : N) (x : Obj A) :=
  ∃ V, slice B U i V ∧ Presents A V x

theorem names_def (a : Term Γ.real u) (b : Term Γ.num n) (h : Shown B Γ p) :
    Defined B Γ (fun x => names A (u x) (n x) (p x)) := by
  refine Defined.exR ?_
  intro Y Δ π m v k
  exact (slice_def (m.real a) (m.num b) k).and (presents_def s k (h.comp (m.ground B)))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem names.single {i : N} (p : names A U i x) (q : names A U i y) : x = y := by
  obtain ⟨_,k,a⟩ := p
  obtain ⟨_,l,b⟩ := q
  exact same (slice.unique k l) a b

theorem pick {P : N → Obj A → Prop} (d : WPredicate P) (k : ∀ i, ∃ x, P i x) :
    ∃ U, ∀ i, ∃ x, names A U i x ∧ P i x := by
  let T (i : N) (Z : R) := ∃ x, Presents A Z x ∧ P i x
  have c (i) : ∃ Z, T i Z := by
    obtain ⟨x,p⟩ := k i
    obtain ⟨Z,h⟩ := give s x
    exact ⟨Z,x,h,p⟩
  have g : ∀ {X : Type} {Γ : Ctx N R O X} {i : X → N} {r : X → R},
      Term Γ.num i → Term Γ.real r → Defined B Γ (fun x => T (i x) (r x)) := by
    intro X Γ i r a b
    refine exObj s ?_
    intro Y Δ π m x t
    exact (presents_def s (m.real b) t).and (d (m.num a) t)
  obtain ⟨U,f,l,q⟩ := by_number s A (P:=T) g c
  refine ⟨U,fun i => ?_⟩
  obtain ⟨x,h,p⟩ := q i
  exact ⟨x,⟨_,l i,h⟩,p⟩

#print axioms pick
end Countable
end Inner

end OneY.WeakTR.Source
