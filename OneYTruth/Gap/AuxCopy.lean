import OneYTruth.Gap.AuxCompareCode
import OneYTruth.Gap.AuxTransfer
import OneYTruth.Gap.SetTreeBasic

/-! A transitive realization of the old part suffices. Its range
may be any definable class of the ground universe. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

open Thin Reduct
open SetTree (Obj Expr)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : SetTree.Arithmetic B.test B.sets}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y}

structure Copy (H : HeadData V) (B : Frame K r m N R O)
    (A : SetTree.Arithmetic B.test B.sets) where
  j : Old V → Obj A
  injective : Injective j
  faithful : ∀ x y, SetTree.mem (j x) (j y) ↔ Mem (part V) x y
  down : ∀ z y, SetTree.mem z (j y) → ∃ x, j x = z
  omega : j (NatPlus.wObj H) = SetTree.omega A
  range : Class (B:=B) (Set.range j)

namespace Copy
variable (G : Copy H B A)

theorem nums (i : N) : ∃ n : Num V,
    G.j (OldInduction.old H n) = SetTree.num A i := by
  have l : SetTree.mem (SetTree.num A i) (G.j (NatPlus.wObj H)) :=
    G.omega.symm ▸ (SetTree.numbers _ _).mpr ⟨_,rfl⟩
  obtain ⟨x,b⟩ := G.down _ _ l
  rw [← b,G.faithful] at l
  exact ⟨⟨x.val,(H.numbers _).mpr l⟩,b⟩

noncomputable def e : N ≃ Num V := Equiv.ofBijective (fun i => (G.nums i).choose) (by
  constructor
  · intro i j q
    exact SetTree.injective A (((G.nums i).choose_spec.symm.trans
      (congrArg (fun n => G.j (OldInduction.old H n)) q)).trans (G.nums j).choose_spec)
  intro n
  have l : SetTree.mem (G.j (OldInduction.old H n)) (SetTree.omega A) := by
    rw [← G.omega,G.faithful]
    exact (H.numbers _).mp n.property
  obtain ⟨i,g⟩ := (SetTree.numbers _ _).mp l
  exact ⟨i,Subtype.ext (congrArg (fun z : Old V => z.val) (G.injective ((G.nums i).choose_spec.trans g)))⟩)

theorem num (i : N) : G.j (OldInduction.old H (G.e i)) = SetTree.num A i :=
  (G.nums i).choose_spec

theorem double {x y z : Old V} (p : Graph.Double (part V) z x y) :
    Graph.Double (SetTree.V A) (G.j z) (G.j x) (G.j y) := by
  intro u
  constructor
  · intro m
    obtain ⟨b,rfl⟩ := G.down u z m
    exact ((p b).mp ((G.faithful _ _).mp m)).imp (congrArg G.j) (congrArg G.j)
  rintro (rfl|rfl)
  · exact (G.faithful _ _).mpr ((p x).mpr (.inl rfl))
  exact (G.faithful _ _).mpr ((p y).mpr (.inr rfl))

theorem pair {x y z : Old V} (p : Graph.Pair (part V) z x y) :
    G.j z = SetTree.pair (G.j x) (G.j y) := by
  obtain ⟨s,d,a,b,c⟩ := p
  exact SetTree.pair_iff.mp ⟨_,_,G.double a,G.double b,G.double c⟩

variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)
include h
theorem ex {P : X → Old V → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → Old V, Object Δ (G.j ∘ z) → Def B Δ (fun y => P (π y) (z y))) :
    Def B Γ (fun x => ∃ z, P x z) := by
  have k : Def B Γ (fun x => ∃ u, ∃ z, G.j z = u ∧ P x z) := by
    refine exObj h ?_
    intro Y Δ π m u a
    let T (y : Y) := u y ∈ Set.range G.j
    let z (y : {y // T y}) := y.property.choose
    have q : G.j ∘ z = u ∘ Subtype.val := funext fun y => y.property.choose_spec
    have e : Object (Δ.sub T) (G.j ∘ z) := by
      rw [q]
      exact a.comp ((Map.sub Δ T).ground B)
    refine (Def.guard (Q:=fun y : {y // T y} => P (π y.val) (z y)) (G.range a)
      (d _ (m.trans (Map.sub _ T)) _ e)).congr fun y => ?_
    constructor
    · rintro ⟨l,p⟩
      exact ⟨_,l.choose_spec,p⟩
    rintro ⟨v,t,p⟩
    have b : T y := ⟨_,t⟩
    refine ⟨b,?_⟩
    change P (π y) b.choose
    rwa [← G.injective (t.trans b.choose_spec.symm)]
  exact k.congr fun _ => by simp

#print axioms ex
end Copy
end OmegaY.PTO.Gap.Aux
