import OneYTruth.Gap.SetTreeHC

/-!
# Internally countable families of hereditary countables

The selected enumerations are uniform over the constructible class.
A single partial enumeration of the union of their supports gives
a transitive bound without appealing to countable choice.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


variable {i j x y z u v d t r c : Obj A}
  {S T : Obj A → Prop} {R : Obj A → Obj A → Prop}

theorem exPair {R : X → Obj A → Obj A → Prop} (h : Term Γ f)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ i j : Y → Obj A, Term Δ i → Term Δ j → Def Δ (fun z => R (π z) (i z) (j z))) :
    Def Γ (fun x => ∃ i j, f x = pair i j ∧ R x i j) := by
  have p : Def Γ (fun x => ∃ i, L i ∧ ∃ j, L j ∧ f x = pair i j ∧ R x i j) := by
    refine exL ?_
    intro Y Δ π m i a
    refine exL ?_
    intro Z Θ ρ n j b
    exact (Def.pair (h.comp (m.trans n)) (a.comp n) b).and (d _ (m.trans n) _ _ (a.comp n) b)
  refine p.congr fun z => ⟨fun ⟨i,_,j,_,k⟩ => ⟨i,j,k⟩,?_⟩
  rintro ⟨i,j,e,r⟩
  obtain ⟨l,m⟩ := unpair (e ▸ h.inside z)
  exact ⟨_,l,_,m,e,r⟩

def Witness (x f : Obj A) := ∃ t, L t ∧ Support x t f
def Selected (x : Obj A) := Letters.Select (Witness x)

theorem witness_def : Binary (@Witness _ W D A) := by
  intro X Γ x f a b
  refine exL ?_
  intro Y Δ π m t u
  exact support_def (a.comp m) u (b.comp m)

theorem selected_def : Binary (@Selected _ W D A) := by
  intro X Γ x f a b
  refine select_def (R := fun z => Witness (x z)) b ?_
  intro Y Δ π m t u
  exact witness_def (a.comp m) u

theorem selected (h : HC x) : ∃ f, Selected x f := by
  have d : Unary (Witness x) := fun t => witness_def (Term.const h.inside) t
  obtain ⟨t,l,f,w,p⟩ := hc_iff.mp h
  exact select d ⟨_,w,_,l,p⟩

def Lookup (p y : Obj A) := ∃ x i, p = pair x i ∧ ∃ f, L f ∧
  Selected x f ∧ Graph.Entry (V A) f i y

theorem lookup_def : Binary (@Lookup _ W D A) := by
  intro X Γ p y a b
  refine exPair a ?_
  intro Y Δ π m x i t v
  refine exL ?_
  intro Z Θ ρ n f u
  exact (selected_def (t.comp n) u).and (Def.entry u (v.comp n) (b.comp (m.trans n)))

theorem Lookup.single (p : Lookup x y) (q : Lookup x z) : y = z := by
  obtain ⟨a,i,rfl,f,_,s,w⟩ := p
  obtain ⟨b,j,e,g,_,t,v⟩ := q
  obtain ⟨rfl,rfl⟩ := pair_split e
  obtain rfl := Letters.Select.single s t
  obtain ⟨_,_,_,_,h⟩ := s.2.1
  exact h.1.single w v

theorem envelope (h : Small S) (k : ∀ x, S x → HC x) :
    ∃ a, L a ∧ Trans a ∧ Small (fun x => mem x a) ∧ ∀ x, S x → mem x a := by
  let P (p : Obj A) := ∃ x i, S x ∧ mem i (omega A) ∧ p = pair x i
  let T (y : Obj A) := ∃ p, P p ∧ Lookup p y
  have s : Small P := h.product (Small.nats A)
  have small : Small T := s.map (R := Lookup) lookup_def
    (fun _ _ _ _ a b => a.single b) (fun _ _ _ ⟨_,_,_,_,l,_,e⟩ => (coords l e).2)
  have intro' {x f a y : Obj A} (m : S x) (t : Selected x f)
      (q : Graph.Surj (V A) f (omega A) a) (v : mem y a) : T y := by
    obtain ⟨i,w⟩ := (q.2 _).mp v
    exact ⟨_,⟨_,_,m,q.1.domain w,rfl⟩,x,i,rfl,f,t.1,t,w⟩
  have trans (x y) (u : T x) (v : mem y x) : T y := by
    obtain ⟨_,⟨b,i,m,_,rfl⟩,w,j,e,f,_,t,p⟩ := u
    obtain ⟨rfl,rfl⟩ := pair_split e
    obtain ⟨a,_,_,n,q⟩ := t.2.1
    exact intro' m t q (n _ ((q.2 _).mpr ⟨_,p⟩) _ v)
  obtain ⟨a,l,e⟩ := small.collect trans
  refine ⟨a,l,fun _ m _ n => (e _).mpr (trans _ _ ((e _).mp m) n),
    small.congr (fun _ => (e _).symm),?_⟩
  intro x m
  obtain ⟨f,t⟩ := selected (k _ m)
  obtain ⟨_,_,v,_,q⟩ := t.2.1
  exact (e _).mpr (intro' m t q v)

theorem Small.set (h : Small S) (k : ∀ x, S x → HC x) :
    ∃ a, HC a ∧ ∀ x, mem x a ↔ S x := by
  obtain ⟨a,l,t,s,e⟩ := envelope h k
  obtain ⟨b,m,p⟩ := Unary.separate (P := S) h.definable l
  exact ⟨b,from_subset s (fun _ _ h => t _ h _) m (fun _ v => ((p _).mp v).1),
    fun _ => (p _).trans (and_iff_right_of_imp (e _))⟩

theorem HC.image (h : HC x) (d : Binary R)
    (one : ∀ i y z, mem i x → R i y → R i z → y = z)
    (r : ∀ i y, mem i x → R i y → HC y) :
    ∃ a, HC a ∧ ∀ y, mem y a ↔ ∃ i, mem i x ∧ R i y :=
  (h.small.map d one (fun i y m p => (r i y m p).inside)).set
    (fun _ ⟨_,h,p⟩ => r _ _ h p)

theorem HC.function (h : HC x) (d : Binary R)
    (one : ∀ i y z, mem i x → R i y → R i z → y = z)
    (r : ∀ i y, mem i x → R i y → HC y)
    (p : ∀ i, mem i x → ∃ y, R i y) :
    ∃ f, HC f ∧ Graph.OnDomain (V A) f x ∧
      ∀ i y, Graph.Entry (V A) f i y ↔ mem i x ∧ R i y := by
  let B (i z) := ∃ y, L y ∧ R i y ∧ z = SetTree.pair i y
  have b : Binary B := by
    intro X Γ i z u v
    refine exL ?_
    intro Y Δ π m y k
    exact (d (u.comp m) k).and (Def.pair (v.comp m) (u.comp m) k)
  obtain ⟨f,m,e⟩ := h.image b (by
    rintro i _ _ n ⟨y,_,v,rfl⟩ ⟨z,_,u,rfl⟩
    exact congrArg _ (one _ _ _ n v u)) (by
    rintro i _ n ⟨y,_,v,rfl⟩
    exact (h.down n).pair (r _ _ n v))
  have q (i y) : Graph.Entry (V A) f i y ↔ mem i x ∧ R i y := by
    rw [entry_iff,e]
    refine ⟨?_,fun ⟨n,u⟩ => ⟨_,n,_,(r _ _ n u).inside,u,rfl⟩⟩
    rintro ⟨j,n,z,_,u,t⟩
    obtain ⟨rfl,rfl⟩ := pair_split t
    exact ⟨n,u⟩
  refine ⟨f,m,⟨?_,?_⟩,q⟩
  · intro z t
    obtain ⟨i,n,y,_,_,rfl⟩ := (e _).mp t
    exact ⟨_,_,n,pair_iff.mpr rfl⟩
  intro i n
  obtain ⟨y,u⟩ := p _ n
  exact ⟨_,(q _ _).mpr ⟨n,u⟩,fun z w => one i z y n ((q _ _).mp w).2 u⟩

theorem HC.graph (h : HC x) (m : L z) (p : Graph.OnDomain (V A) z x)
    (k : ∀ i y, Graph.Entry (V A) z i y → HC y) : HC z := by
  have d : Binary (Graph.Entry (V A) z) := fun i y => Def.entry (Term.const m) i y
  obtain ⟨f,t,r,e⟩ := h.function d (fun _ _ _ _ a b => p.single a b)
    (fun _ _ _ u => k _ _ u) (fun i n => by obtain ⟨_,u,_⟩ := p.2 i n; exact ⟨_,u⟩)
  have eq : f = z := by
    apply ext
    intro w
    constructor
    · intro a
      obtain ⟨i,y,_,b⟩ := r.1 _ a
      exact (pair_iff.mp b).symm ▸ (entry_iff.mp ((e _ _).mp ⟨_,a,b⟩).2)
    intro a
    obtain ⟨i,y,n,b⟩ := p.1 _ a
    exact (pair_iff.mp b).symm ▸ (entry_iff.mp ((e _ _).mpr ⟨n,_,a,b⟩))
  exact eq ▸ t

theorem HC.surj (h : HC x) (e : ∃ y, mem y x) :
    ∃ f, HC f ∧ Graph.Surj (V A) f (omega A) x := by
  obtain ⟨f,l,q⟩ := h.small.surj h.inside e
  exact ⟨_,(omega_hc A).graph l q.1 (fun _ _ p => h.down ((q.2 _).mpr ⟨_,p⟩)),q⟩

#print axioms HC.image
#print axioms HC.function
#print axioms HC.surj

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
