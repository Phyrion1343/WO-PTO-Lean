import OneYTruth.Gap.SetTreeRelative

/-!
# Products and bounded graphs in the constructible class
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


variable {x y z : Obj A}

abbrev Model (A : Arithmetic W D) := Subtype (@L _ W D A)

theorem Def.real {φ : Formula} (m : Matrix false φ) (e : ℕ → X → Obj A)
    (h : ∀ i, Term Γ (e i))
    (r : ∀ u, φ.Real (Restrict L) (fun _ => True)
      (fun i => ⟨e i u,(h i).inside u⟩) (fun _ _ => False) ↔ P u) : Def Γ P :=
  ⟨φ,m,e,h,fun u => (on_real m (M := L) (fun i => ⟨e i u,(h i).inside u⟩)
    (fun _ _ => False)).trans (r u)⟩

theorem Def.pair (h : Term Γ f) (u : Term Γ g) (v : Term Γ k) :
    Def Γ (fun x => f x = SetTree.pair (g x) (k x)) := by
  refine real (Pure.pair_matrix 0 1 2) (fun i => if i = 0 then f else if i = 1 then g else k)
    (by intro i; split_ifs <;> assumption) ?_
  exact fun x => (Graph.pair_real _ _ _).trans
    (((core_L A).window.pair _ _ _).trans pair_iff)

theorem Def.entry (h : Term Γ f) (u : Term Γ g) (v : Term Γ k) :
    Def Γ (fun x => Graph.Entry (V A) (f x) (g x) (k x)) := by
  refine real (Pure.entry_matrix 0 1 2) (fun i => if i = 0 then f else if i = 1 then g else k)
    (by intro i; split_ifs <;> assumption) ?_
  exact fun x => (Graph.entry_real _ _ _).trans ((core_L A).window.entry _ _ _)

theorem Def.domain (h : Term Γ f) (u : Term Γ g) :
    Def Γ (fun x => Graph.OnDomain (V A) (f x) (g x)) := by
  refine real (Pure.on_matrix 0 1) (fun i => if i = 0 then f else g)
    (by intro i; split <;> assumption) ?_
  exact fun x => (Graph.onDomain_real _ _).trans ((core_L A).window.onDomain _ _)

theorem Def.subset (h : Term Γ f) (u : Term Γ g) :
    Def Γ (fun x => ∀ y, SetTree.mem y (f x) → SetTree.mem y (g x)) :=
  allMem h (fun _ m _ t => Def.mem t (u.comp m))

theorem Def.transitive (h : Term Γ f) : Def Γ (fun x => Trans (f x)) := by
  refine allMem h ?_
  intro Y Δ π m x k
  exact Def.subset k (h.comp m)

theorem Def.ordinal (h : Term Γ f) : Def Γ (fun x => Ord (f x)) :=
  (Def.transitive h).and (allMem h fun _ _ _ t => Def.transitive t)

theorem Def.ext (h : Term Γ f) {S : X → Obj A → Prop}
    (s : ∀ x z, S x z → L z)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Obj A, Term Δ y → Def Δ (fun z => S (π z) (y z))) :
    Def Γ (fun x => ∀ y, SetTree.mem y (f x) ↔ S x y) := by
  refine (allL (P := fun x y => SetTree.mem y (f x) ↔ S x y)
    (fun π m y t => (Def.mem t (h.comp m)).iff (d π m y t))).congr fun x => ?_
  exact ⟨fun p y => ⟨fun a => (p y ((h.inside _).down a)).mp a,fun a =>
    (p y (s _ _ a)).mpr a⟩,fun p y _ => p y⟩

theorem Def.adjoin (h : Term Γ f) (u : Term Γ g) (v : Term Γ k) :
    Def Γ (fun x => Adjoin (f x) (g x) (k x)) :=
  Def.ext v (fun x _ a => a.elim (h.inside x).down (fun e => e.symm ▸ u.inside x))
    (fun _ m _ t => (Def.mem t (h.comp m)).or (Def.eq t (u.comp m)))

theorem Binary.pull {R : Obj A → Obj A → Prop} (d : Binary R) :
    Relation (fun x y => L x ∧ L y ∧ R x y) := by
  intro X Γ f g h u
  let P (x : X) := L (f x) ∧ L (g x)
  let T := {x // P x}
  let s : Set (T → Obj A) := {f ∘ Subtype.val,g ∘ Subtype.val}
  have a : Term s (f ∘ Subtype.val) := ⟨fun x => x.property.1,.inl (.inl rfl)⟩
  have b : Term s (g ∘ Subtype.val) := ⟨fun x => x.property.2,.inl (.inr rfl)⟩
  have e (z) (w : z ∈ s) : Expr (Γ.sub P) z := by
    rcases w with rfl|rfl
    · exact h.comp (SetTree.Map.sub Γ P)
    exact u.comp (SetTree.Map.sub Γ P)
  have p : SetTree.Def A Γ P := (class_def h).and (class_def u)
  refine (p.guard (Q := fun x => R (f x.val) (g x.val)) ((d a b).pull e)).congr ?_
  exact fun _ => ⟨fun ⟨l,c⟩ => ⟨l.1,l.2,c⟩,fun ⟨e,t,c⟩ => ⟨⟨e,t⟩,c⟩⟩

theorem Unary.pull {P : Obj A → Prop} (d : Unary P) : Property (fun x => L x ∧ P x) := by
  have t : Binary (fun x (_ : Obj A) => P x) := fun h _ => d h
  intro X Γ f h
  exact (t.pull h h).congr fun _ => by tauto

theorem product_bound_L (h : L x) (k : L y) :
    ∃ t, L t ∧ ∀ i j, mem i x → mem j y → mem (pair i j) t := by
  obtain ⟨r,p⟩ := product_bound x y
  obtain ⟨s,q⟩ := Property.separate (P := L) class_def r
  obtain ⟨_,b,_,_,v,e⟩ := bound_L (a := s) (fun _ m => ((q _).mp m).2)
  exact ⟨b,v.inside,fun i j a b =>
    e _ ((q _).mpr ⟨p _ _ a b,(h.down a).pair (k.down b)⟩)⟩

theorem relation {P : Obj A → Obj A → Prop} (p : Binary P) (a : L x) (c : L y)
    (b : ∀ i j, P i j → mem i x ∧ mem j y) :
    ∃ z : Obj A, L z ∧ (∀ u, mem u z ↔ ∃ i j, P i j ∧ u = pair i j) ∧
      ∀ i j, Graph.Entry (V A) z i j ↔ P i j := by
  obtain ⟨t,l,m⟩ := product_bound_L a c
  have e : Unary (fun z => ∃ i j, P i j ∧ z = pair i j) := by
    intro X Γ z h
    have q : Def Γ (fun u => ∃ i, L i ∧ ∃ j, L j ∧ P i j ∧ z u = pair i j) := by
      refine exL ?_
      intro Y Δ π n i d
      refine exL ?_
      intro Z Θ ρ r j w
      exact (p (d.comp r) w).and (Def.pair (h.comp (n.trans r)) (d.comp r) w)
    refine q.congr fun _ => ⟨fun ⟨i,_,j,_,v,k⟩ => ⟨i,j,v,k⟩,?_⟩
    rintro ⟨i,j,v,k⟩
    exact ⟨i,a.down (b _ _ v).1,j,c.down (b _ _ v).2,v,k⟩
  obtain ⟨z,d,k⟩ := e.separate l
  have r (u) : mem u z ↔ ∃ i j, P i j ∧ u = pair i j := by
    refine (k _).trans (and_iff_right_of_imp ?_)
    rintro ⟨i,j,h,rfl⟩
    exact m i j (b i j h).1 (b i j h).2
  refine ⟨z,d,r,fun i j => entry_iff.trans ((r _).trans ⟨?_,fun h => ⟨i,j,h,rfl⟩⟩)⟩
  rintro ⟨u,v,h,s⟩
  obtain ⟨rfl,rfl⟩ := pair_split s
  exact h

theorem function {P : Obj A → Obj A → Prop} (p : Binary P) (a : L x) (c : L y)
    (b : ∀ i j, P i j → mem i x ∧ mem j y)
    (t : ∀ i, mem i x → ∃ j, P i j)
    (s : ∀ i j k, P i j → P i k → j = k) :
    ∃ z : Obj A, L z ∧ Graph.OnDomain (V A) z x ∧
      ∀ i j, Graph.Entry (V A) z i j ↔ P i j := by
  obtain ⟨z,l,h,r⟩ := relation p a c b
  refine ⟨z,l,⟨?_,?_⟩,r⟩
  · intro u q
    obtain ⟨i,j,m,e⟩ := (h _).mp q
    exact ⟨i,j,(b _ _ m).1,pair_iff.mpr e⟩
  intro i m
  obtain ⟨j,u⟩ := t _ m
  exact ⟨j,(r _ _).mpr u,fun k l => s _ _ _ ((r _ _).mp l) u⟩

#print axioms relation
#print axioms function

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
