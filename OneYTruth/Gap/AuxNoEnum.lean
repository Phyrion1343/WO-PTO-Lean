import OneYTruth.Gap.AuxEnumerate

/-! If the old part contains all the ordinals of the ground universe,
even the additional objects cannot enumerate its height. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}


namespace Tower
open SetTree (Obj Expr)
variable {A : SetTree.Arithmetic B.test B.sets}
open scoped Classical
noncomputable section
open Thin Reduct
variable [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O] (h : Good B S)

namespace HeadClass
variable (L : HeadClass B A)
theorem double_ground (x y : Obj A) :
    Graph.Double (L.rel h) (.inl (SetTree.double x y)) (.inl x) (.inl y) := by
  rintro (z|z)
  · simpa [Mem,rel,V,mem,base] using SetTree.mem_double x y z
  simp [Mem,rel,V,mem,kids]

theorem pair_ground (x y : Obj A) :
    Graph.Pair (L.rel h) (.inl (SetTree.pair x y)) (.inl x) (.inl y) :=
  ⟨_,_,L.double_ground h _ _,L.double_ground h _ _,L.double_ground h _ _⟩

theorem entry_ground (f : U B A) (x y : Obj A) :
    Graph.Entry (L.rel h) f (.inl x) (.inl y) ↔ base f (SetTree.pair x y) := by
  constructor
  · rintro ⟨t,e,p⟩
    obtain rfl := Thin.Val.Bounded.pair_unique (L.head h) p (L.pair_ground h _ _)
    exact e
  exact fun e => ⟨.inl (SetTree.pair x y),e,L.pair_ground h _ _⟩

variable (allOrd : ∀ x, SetTree.Build.Ord x → L.M x)
include allOrd
theorem height_iff (x : Obj A) :
    Mem (L.rel h) (.inl x) (L.head h).height ↔ SetTree.Build.Ord x := by
  rw [(L.head h).ordinals]
  change mem (.inl x) L.carrier ∧ Head.Ord (V _ _) (.inl x) ↔ _
  rw [L.old_iff,ord_ground]
  exact and_iff_right_of_imp (allOrd _)

theorem noEnum : ¬∃ f, Graph.Surj (L.rel h) f (L.head h).omega (L.head h).height := by
  rintro ⟨f,t⟩
  let p := fun i x => Graph.Entry (L.rel h) f (nat B A i) (.inl x)
  have e (x : Obj A) : SetTree.Build.Ord x ↔ ∃ i, p i x := by
    rw [← L.height_iff h allOrd,t.2]
    constructor
    · rintro ⟨z,k⟩
      obtain ⟨i,rfl⟩ := (numbers _).mp (t.1.domain k)
      exact ⟨i,k⟩
    exact fun ⟨i,k⟩ => ⟨_,k⟩
  have test : ∀ {X : Type} {Γ : Ctx N R O X} {i : X → N} {x : X → Obj A},
      Term Γ.num i → Object Γ x → Def B Γ (fun y => p (i y) (x y)) := by
    intro X Γ i x a b
    have u := (Expr.num (Γ:=ground B Γ) A a).pair b
    exact (members h f u).congr fun y => (L.entry_ground h f _ _).symm
  have single : ∀ {i x y}, p i x → p i y → x = y :=
    fun {_ _ _} a b => Sum.inl.inj (t.1.single a b)
  have down : ∀ {i x y}, p i x → SetTree.mem y x → ∃ j, p j y :=
    fun {_ _ _} a b => (e _).mp (SetTree.Build.member_ord ((e _).mpr ⟨_,a⟩) b)
  exact Enumeration.noOrdinals h (⟨p,test,single,down⟩ : Enumeration B A) e

#print axioms noEnum
end HeadClass
end
end Tower
end OmegaY.PTO.Gap.Aux
