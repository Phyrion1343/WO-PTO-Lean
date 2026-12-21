import OneYTruth.WeakTR.Earliest

/-! The disjoint join coding on reals is absolute, injective on both arguments and closed in the inner model. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Choice
open Letters


def sectionBit (x y k : Obj A) :=
  ∃ i, mem i (omega A) ∧ testObj A Raw.fstIndex k i ∧
    ((testObj A Raw.sndIndex k i ∧ mem i x) ∨
      ∃ j, mem j (omega A) ∧ testObj A Raw.succIndex i j ∧ testObj A Raw.sndIndex k j ∧ mem i y)

def JoinedAt (x y z : Obj A) :=
  ∀ k, mem k (omega A) → (mem k z ↔ sectionBit x y k)

variable {U V W : Real A} {Γ₀ : Set (X → Obj A)}

theorem section_def (a : Relative.Term Γ₀ p) (b : Relative.Term Γ₀ q) (h : Relative.Term Γ₀ l) :
    Relative.Def Γ₀ (fun x => sectionBit (p x) (q x) (l x)) := by
  refine Relative.exMem (.const (omega_L A)) ?_
  intro Y Δ π m i u
  refine (rel_test s A _ (h.comp m) u).and
    (((rel_test s A _ (h.comp m) u).and (Relative.Def.mem u (a.comp m))).or
      (Relative.exMem (.const (omega_L A)) ?_))
  intro Z Θ ρ n j v
  exact (rel_test s A _ (u.comp n) v).and
    ((rel_test s A _ (h.comp (m.trans n)) v).and (Relative.Def.mem (u.comp n) (b.comp (m.trans n))))

theorem join_def (a : Relative.Term Γ₀ p) (b : Relative.Term Γ₀ q) (h : Relative.Term Γ₀ l) :
    Relative.Def Γ₀ (fun x => JoinedAt (p x) (q x) (l x)) := by
  refine Relative.allMem (.const (omega_L A)) ?_
  intro Y Δ π m i u
  exact (Relative.Def.mem u (h.comp m)).iff (section_def s (a.comp m) (b.comp m) u)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem section_iff (U V : Real A) (m : N) :
    (∃ i, B.test Raw.fstIndex m i ∧ ((B.test Raw.sndIndex m i ∧ B.mem i U.val) ∨
      ∃ j, B.test Raw.succIndex i j ∧ B.test Raw.sndIndex m j ∧ B.mem i V.val)) ↔
        sectionBit (unbox A U) (unbox A V) (num A m) := by
  constructor
  · rintro ⟨i,f,(⟨g,p⟩|⟨j,a,b,q⟩)⟩
    · exact ⟨_,full A i,(test_num A _ _ _).mpr f,.inl
        ⟨(test_num A _ _ _).mpr g,(bits A _ _).mpr p⟩⟩
    exact ⟨_,full A i,(test_num A _ _ _).mpr f,.inr
      ⟨_,full A j,(test_num A _ _ _).mpr a,(test_num A _ _ _).mpr b,(bits A _ _).mpr q⟩⟩
  rintro ⟨i,v,f,t⟩
  obtain ⟨i,rfl⟩ := (numbers _ _).mp v
  refine ⟨i,(test_num A _ _ _).mp f,?_⟩
  rcases t with ⟨g,p⟩|⟨j,d,a,b,q⟩
  · exact .inl ⟨(test_num A _ _ _).mp g,(bits A _ _).mp p⟩
  obtain ⟨j,rfl⟩ := (numbers _ _).mp d
  exact .inr ⟨j,(test_num A _ _ _).mp a,(test_num A _ _ _).mp b,(bits A _ _).mp q⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem join_iff (U V W : Real A) :
    Joined (universeOf A) U V W ↔ JoinedAt (unbox A U) (unbox A V) (unbox A W) := by
  constructor
  · intro h k l
    obtain ⟨m,rfl⟩ := (numbers _ _).mp l
    exact (bits A W.val m).trans ((h m).trans (section_iff U V m))
  intro h m
  exact (bits A W.val m).symm.trans ((h _ (full A m)).trans (section_iff U V m).symm)

theorem join (U V : Real A) : ∃ W, Joined (universeOf A) U V W := by
  have k : Relative.Unary (sectionBit (unbox A U) (unbox A V)) :=
    fun h => section_def s (.const U.property) (.const V.property) h
  obtain ⟨z,l,r⟩ := k.separate (omega_L A)
  obtain ⟨W,e⟩ := IsReal.name (x:=z) (fun _ h => ((r _).mp h).1) l
  apply Exists.intro W
  rw [join_iff,show unbox A W = z from e]
  exact fun i h => (r _).trans (and_iff_right h)

#print axioms join
end Choice

end Inner

end OneY.WeakTR.Source
