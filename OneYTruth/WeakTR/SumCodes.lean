import OneYTruth.WeakTR.Dependent

/-! Ordered sums are available before using any third-order recursion. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat
abbrev Cl (N R : Type) := N → R → Prop

/-- Only the values of the relation on the field are used. -/
structure Index (B : Structure N R O) where
  dom : R
  rel : R
  wo : InternalWO B dom rel

variable {I J K : Index B}

def Index.inDom (I : Index B) (i : N) := B.mem i I.dom
def Index.lt (I : Index B) (i j : N) := before B I.rel i j

theorem Index.ir (I : Index B) {i} (u : I.inDom i) : ¬I.lt i i := (I.wo.1 i u).1

theorem Index.cmp (I : Index B) {i j} (u : I.inDom i) (v : I.inDom j) :
    B.eqN i j ∨ I.lt i j ∨ I.lt j i := ((I.wo.1 i u).2 j v).1

theorem Index.tr (I : Index B) {i j k} (u : I.inDom i) (v : I.inDom j) (w : I.inDom k)
    (a : I.lt i j) (b : I.lt j k) : I.lt i k := ((I.wo.1 i u).2 j v).2 k w a b

/-- Two disjoint copies with no extraneous elements of the sum domain.
Projection of a coded subset needs only arithmetic comprehension. -/
structure Sums (I J K : Index B) (f g : N → N) : Prop where
  left : ∀ i, K.inDom (f i) ↔ I.inDom i
  right : ∀ i, K.inDom (g i) ↔ J.inDom i
  first : ∀ i j, K.lt (f i) (f j) ↔ I.lt i j
  last : ∀ i j, K.lt (g i) (g j) ↔ J.lt i j
  across : ∀ i j, K.lt (f i) (g j)
  split : ∀ k, K.inDom k → (∃ i, I.inDom i ∧ f i = k) ∨ (∃ i, J.inDom i ∧ g i = k)

def Domain (I J : Index B) (f g : N → N) (k : N) :=
  (∃ i, I.inDom i ∧ f i = k) ∨ (∃ i, J.inDom i ∧ g i = k)

def Rel (I J : Index B) (f g : N → N) (k l : N) :=
  (∃ i j, f i = k ∧ f j = l ∧ I.lt i j) ∨
  (∃ i j, g i = k ∧ g j = l ∧ J.lt i j) ∨
  (∃ i j, f i = k ∧ g j = l)

variable (A : Numbers B)

def Tag (A : Numbers B) (c : N) : N → N := A.raw.pair c

theorem Tag.inj (c : N) : Injective (Tag A c) := fun _ _ h => (SetTree.pair_inj A h).2

theorem Tag.disjoint {c d : N} (e : c ≠ d) (i j) : Tag A c i ≠ Tag A d j :=
  fun h => e (SetTree.pair_inj A h).1

open SetTree (Def single)
theorem Tag.code (c : N) {Γ : SetTree.Ctx B.sets X} {u v : X → N}
    (h : Term Γ.num u) (k : Term Γ.num v) :
    Def A Γ (fun x => Tag A c (u x) = v x) := Def.pair A (Term.const _) h k

theorem Tag.pull (c : N) (T : R) : B.sets (fun i => B.mem (Tag A c i) T) :=
  (Def.edge A (Γ:=single B.sets) (Term.const (asReal B T))
    (Term.const c) (SetTree.arg _)).close

theorem side (I : Index B) (c : N) :
    Def A (single B.sets) (fun k => ∃ i, I.inDom i ∧ Tag A c i = k) := by
  apply SetTree.exN
  intro Y Δ π f i u
  exact (Def.mem A u (Term.const (asReal B I.dom))).and
    (Tag.code A c u (f.num (SetTree.arg _)))

theorem portion (I : Index B) {Γ : SetTree.Ctx B.sets X} {u v : X → N}
    (h : Term Γ.num u) (k : Term Γ.num v) (c : N) :
    Def A Γ (fun x => ∃ i j, Tag A c i = u x ∧ Tag A c j = v x ∧ I.lt i j) := by
  apply SetTree.exN
  intro Y Δ π f i a
  apply SetTree.exN
  intro Z Θ σ g j b
  exact (Tag.code A c (g.num a) ((f.trans g).num h)).and
    ((Tag.code A c b ((f.trans g).num k)).and
      ((Def.edge A (Term.const (asReal B I.rel)) (g.num a) b).congr
        fun _ => (before_iff A _ _ _).symm))

theorem makeCodes (I J : Index B) (c d : N) :
    ∃ D L, (∀ k, B.mem k D ↔ Domain I J (Tag A c) (Tag A d) k) ∧
      ∀ k l, before B L k l ↔ Rel I J (Tag A c) (Tag A d) k l := by
  obtain ⟨D,u⟩ := ((side A I c).or (side A J d)).close
  have h : ∀ {X : Type} {Γ : SetTree.Ctx B.sets X} (i j : X → N),
      Term Γ.num i → Term Γ.num j →
      Def A Γ (fun x => Rel I J (Tag A c) (Tag A d) (i x) (j x)) := by
    intro X Γ i j a b
    refine (portion A I a b c).or ((portion A J a b d).or ?_)
    apply SetTree.exN
    intro Y Δ π f r t
    apply SetTree.exN
    intro Z Θ σ g s w
    exact (Tag.code A c (g.num t) ((f.trans g).num a)).and
      (Tag.code A d w ((f.trans g).num b))
  obtain ⟨⟨_,L,rfl⟩,l⟩ := SetTree.encode (P:=Rel I J (Tag A c) (Tag A d)) h
  exact ⟨D,L,fun i => Iff.of_eq (congrFun u i),
    fun i j => (before_iff A _ _ _).trans (l i j)⟩

#print axioms makeCodes
end Flat

end OneY.WeakTR.Source
