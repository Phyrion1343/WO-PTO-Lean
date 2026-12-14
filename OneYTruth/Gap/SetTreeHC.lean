import OneYTruth.Gap.SetTreeSmall

/-!
# Hereditarily countable constructible objects

All supports and their enumerations belong to the constructible
class. Countability refers to its own integers.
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

def HC (x : Obj A) :=
  ∃ t, L t ∧ Trans t ∧ mem x t ∧ Small (fun z => mem z t)

theorem HC.inside (h : HC x) : L x := by
  obtain ⟨_,p,_,k,_⟩ := h
  exact p.down k

theorem HC.down (h : HC x) (m : mem y x) : HC y := by
  obtain ⟨a,l,p,k,s⟩ := h
  exact ⟨_,l,p,p _ k _ m,s⟩

theorem HC.small (h : HC x) : Small (fun z => mem z x) := by
  have k := h.inside
  obtain ⟨_,_,p,m,s⟩ := h
  exact s.sub (fun t => Def.mem t (.const k)) (p _ m)

theorem from_small (h : Small S) (t : ∀ x y, S x → mem y x → S y)
    (m : S x) : HC x := by
  obtain ⟨a,l,d⟩ := h.collect t
  exact ⟨a,l,fun i u j v => (d _).mpr (t _ _ ((d _).mp u) v),
    (d _).mpr m,h.congr fun _ => (d _).symm⟩

theorem from_subset (h : Small S) (t : ∀ x y, S x → mem y x → S y)
    (l : L x) (m : ∀ y, mem y x → S y) : HC x := by
  refine from_small (h.or (Small.singleton l)) ?_ (.inr rfl)
  rintro u v (k|rfl) e
  · exact .inl (t _ _ k e)
  exact .inl (m _ e)

theorem HC.subset (h : HC x) (l : L y) (sub : ∀ z, mem z y → mem z x) : HC y := by
  obtain ⟨_,_,p,m,s⟩ := h
  exact from_subset s (fun _ _ h => p _ h _) l (fun z e => p _ m _ (sub _ e))

theorem omega_hc (A : Arithmetic W D) : HC (omega A) :=
  from_subset (Small.nats A) (fun _ _ h => (omega_ord A).1 _ h _) (omega_L _) (fun _ m => m)

theorem num_hc (A : Arithmetic W D) (i : N) : HC (num A i) :=
  (omega_hc A).down ((numbers _ _).mpr ⟨i,rfl⟩)

theorem HC.add (h : HC x) (k : HC y) (p : Adjoin x y z) : HC z := by
  have l := h.inside.add k.inside p
  obtain ⟨a,_,m,u,d⟩ := h
  obtain ⟨b,_,n,v,e⟩ := k
  refine from_subset (d.or e) ?_ l ?_
  · rintro x y (t|t) w
    · exact .inl (m _ t _ w)
    exact .inr (n _ t _ w)
  intro w t
  rcases (p _).mp t with r|rfl
  · exact .inl (m _ u _ r)
  exact .inr v

theorem HC.double (h : HC x) (k : HC y) : HC (SetTree.double x y) := by
  obtain ⟨z,p⟩ := adjoin (tag₀ A) x
  refine ((num_hc A _).add h p).add k ?_
  intro t
  rw [mem_double,p]
  exact or_congr (or_iff_right (zero A _)).symm Iff.rfl

theorem HC.pair (h : HC x) (k : HC y) : HC (SetTree.pair x y) :=
  (h.double h).double (h.double k)

theorem HC.join (h : HC x) (k : HC y) : ∃ z, HC z ∧ Union (V A) x y z := by
  obtain ⟨z,l,p⟩ := (core_L A).join h.inside k.inside
  obtain ⟨a,_,m,u,d⟩ := h
  obtain ⟨b,_,n,v,e⟩ := k
  refine ⟨z,from_subset (d.or e) ?_ l ?_,p⟩
  · rintro x y (t|t) w
    · exact .inl (m _ t _ w)
    exact .inr (n _ t _ w)
  intro w t
  exact ((p _).mp t).imp (m _ u _) (n _ v _)

theorem Def.surj (h : Term Γ f) (a : Term Γ g) (b : Term Γ k) :
    Def Γ (fun z => Graph.Surj (V A) (f z) (g z) (k z)) := by
  refine (Def.domain h a).and ?_
  have eq : Def Γ (fun z => ∀ y, SetTree.mem y (k z) ↔
      ∃ i, L i ∧ Graph.Entry (V A) (f z) i y) := by
    refine Def.ext b (fun x _ ⟨_,_,u⟩ => (coords (h.inside x) u).2) ?_
    intro Y Δ π m y t
    refine exL ?_
    intro Z Θ ρ n i e
    exact Def.entry (h.comp (m.trans n)) e (t.comp n)
  exact eq.congr fun _ => forall_congr' fun _ =>
    iff_congr Iff.rfl (exists_congr fun _ => and_iff_right_of_imp
      fun u => (coords (h.inside _) u).1)

def Support (x t f : Obj A) :=
  mem x t ∧ Trans t ∧ Graph.Surj (V A) f (omega A) t

theorem support_def (h : Term Γ f) (a : Term Γ g) (b : Term Γ k) :
    Def Γ (fun z => Support (f z) (g z) (k z)) :=
  (Def.mem h a).and ((Def.transitive a).and (Def.surj b (Term.const (omega_L _)) a))

theorem hc_iff : HC x ↔ ∃ t, L t ∧ ∃ f, L f ∧ Support x t f := by
  constructor
  · rintro ⟨t,l,p,m,s⟩
    obtain ⟨f,g,q⟩ := s.surj l ⟨_,m⟩
    exact ⟨t,l,f,g,m,p,q⟩
  rintro ⟨t,l,f,g,m,p,q⟩
  exact ⟨_,l,p,m,Small.ofSurj l g q⟩

theorem hc_def : Unary (@HC _ W D A) := by
  intro X Γ x h
  have d : Def Γ (fun z => ∃ t, L t ∧ ∃ f, L f ∧ Support (x z) t f) := by
    refine exL ?_
    intro Y Δ π m t u
    refine exL ?_
    intro Z Θ ρ n f v
    exact support_def (h.comp (m.trans n)) (u.comp n) v
  exact d.congr fun _ => hc_iff.symm

theorem hc_property : Property (@HC _ W D A) := by
  intro X Γ x h
  exact (Unary.pull (P := HC) hc_def h).congr fun _ => and_iff_right_of_imp HC.inside

theorem core_hc (A : Arithmetic W D) : Core (@HC _ W D A) :=
  ⟨⟨hc_property,fun _ => (omega_hc A).down,fun h k => h.pair k,
    fun h k p => h.add k p⟩,fun {_ _} h m => h.down m,omega_hc A,fun h k => h.join k⟩

#print axioms core_hc

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
