import OneYTruth.Gap.SetTreeHCImage

/-!
# The head axioms in the hereditarily countable constructible class

Separation and Replacement hold for every standard pure membership
matrix with arbitrary head parameters. The proofs retain the original
internal natural numbers.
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
abbrev HObj (A : Arithmetic W D) := Subtype (@HC _ W D A)

theorem hc_on {φ : Formula} (m : Matrix false φ)
    {σ : X → ℕ → Obj A} (e : ∀ i, Term Γ (fun x => σ x i)) :
    Def Γ (fun x => On HC (σ x) φ) := by
  induction m generalizing X with
  | eq i j => exact Def.eq (e i) (e j)
  | mem i j => exact Def.mem (e i) (e j)
  | neg _ ih => exact (ih e).neg
  | both _ _ ih jh => exact (ih e).and (jh e)
  | @exists' p i _ _ ih =>
    have d : Def Γ (fun x => ∃ y, L y ∧ HC y ∧ On HC (update (σ x) i y) p) := by
      refine exL ?_
      intro Y Δ π k q v
      refine (hc_def v).and (ih (σ := fun y => update (σ (π y)) i (q y)) ?_)
      intro j
      by_cases t : j = i
      · simp only [t,update_self]; exact v
      simp only [update_of_ne t]; exact (e j).comp k
    exact d.congr fun _ => exists_congr fun _ => and_iff_right_of_imp fun h => h.1.inside
  | @bd p i j ne _ ih =>
    have d : Def Γ (fun x => ∃ y, L y ∧ HC y ∧ mem y (σ x j) ∧
        On HC (update (σ x) i y) p) := by
      refine exL ?_
      intro Y Δ π k q v
      refine (hc_def v).and ((Def.mem v ((e j).comp k)).and
        (ih (σ := fun y => update (σ (π y)) i (q y)) ?_))
      intro l
      by_cases t : l = i
      · simp only [t,update_self]; exact v
      simp only [update_of_ne t]; exact (e l).comp k
    refine d.congr fun _ => ?_
    simp only [On,bounded,bel,update_self,update_of_ne ne.symm]
    exact exists_congr fun _ => and_iff_right_of_imp fun h => h.1.inside

theorem separate_hc {φ : Formula} (m : Matrix false φ)
    (σ : ℕ → HObj A) (ζ : ℕ → HObj A → Prop) :
    ∃ y, ∀ z, Mem (Restrict HC) z y ↔ Mem (Restrict HC) z (σ 1) ∧
      φ.Real (Restrict HC) (fun _ => True) (update σ 0 z) ζ := by
  let P := fun z => On HC (update (Subtype.val ∘ σ) 0 z) φ
  have d : Unary P := by
    intro X Γ z h
    refine hc_on m (σ := fun x => update (Subtype.val ∘ σ) 0 (z x)) ?_
    intro i
    by_cases t : i = 0
    · simp only [t,update_self]; exact h
    simp only [update_of_ne t]; exact Term.const (σ i).property.inside
  obtain ⟨y,l,k⟩ := d.separate (σ 1).property.inside
  have hy := (σ 1).property.subset l (fun _ p => ((k _).mp p).1)
  refine ⟨⟨y,hy⟩,fun z => (k z.val).trans (and_congr Iff.rfl ?_)⟩
  refine Iff.trans ?_ (on_real m (update σ 0 z) ζ)
  apply on_congr m
  intro i _
  by_cases e : i = 0 <;> simp [e]

theorem replace_hc {φ : Formula} (m : Matrix false φ)
    (σ : ℕ → HObj A) (ζ : ℕ → HObj A → Prop)
    (u : ∀ x, Mem (Restrict HC) x (σ 2) → ∃ y, ∀ z,
      φ.Real (Restrict HC) (fun _ => True) (update (update σ 0 x) 1 z) ζ ↔ z = y) :
    ∃ a, ∀ z, Mem (Restrict HC) z a ↔ ∃ x, Mem (Restrict HC) x (σ 2) ∧
      φ.Real (Restrict HC) (fun _ => True) (update (update σ 0 x) 1 z) ζ := by
  let P (x y) := HC y ∧ On HC (update (update (Subtype.val ∘ σ) 0 x) 1 y) φ
  have d : Binary P := by
    intro X Γ x y h k
    refine (hc_def k).and
      (hc_on m (σ := fun t => update (update (Subtype.val ∘ σ) 0 (x t)) 1 (y t)) ?_)
    intro i
    by_cases t : i = 1
    · simp only [t,update_self]; exact k
    simp only [update_of_ne t]
    by_cases s : i = 0
    · simp only [s,update_self]; exact h
    simp only [update_of_ne s]; exact Term.const (σ i).property.inside
  have rel (x y : HObj A) : P x.val y.val ↔
      φ.Real (Restrict HC) (fun _ => True) (update (update σ 0 x) 1 y) ζ := by
    refine (and_iff_right y.property).trans (Iff.trans ?_ (on_real m _ ζ))
    apply on_congr m
    intro i _
    by_cases e : i = 1
    · simp [e]
    by_cases q : i = 0 <;> simp [e,q]
  have s (x y z) (h : mem x (σ 2).val) (l : P x y) (k : P x z) : y = z := by
    let a : HObj A := ⟨_,(σ 2).property.down h⟩
    obtain ⟨w,t⟩ := u a h
    exact congrArg Subtype.val (((t ⟨y,l.1⟩).mp ((rel a _).mp l)).trans
      ((t ⟨z,k.1⟩).mp ((rel a _).mp k)).symm)
  obtain ⟨a,t,k⟩ := (σ 2).property.image d s (fun _ _ _ p => p.1)
  refine ⟨⟨a,t⟩,fun z => (k _).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,e,p⟩
    exact ⟨⟨x,(σ 2).property.down e⟩,e,(rel _ _).mp p⟩
  rintro ⟨x,e,p⟩
  exact ⟨_,e,(rel _ _).mpr p⟩

theorem HC.union (h : HC x) :
    ∃ b, HC b ∧ ∀ z, mem z b ↔ ∃ y, mem y x ∧ mem z y := by
  have d : Unary (fun z => ∃ y, mem y x ∧ mem z y) :=
    fun t => exMem (Term.const h.inside) fun _ m _ s => Def.mem (t.comp m) s
  obtain ⟨a,l,p,k,g⟩ := h
  obtain ⟨b,t,q⟩ := d.separate l
  exact ⟨b,from_subset g (fun _ _ h => p _ h _) t (fun _ h => ((q _).mp h).1),
    fun _ => (q _).trans (and_iff_right_of_imp fun ⟨_,m,n⟩ => p _ (p _ k _ m) _ n)⟩

theorem head (A : Arithmetic W D) : Head.Model (Restrict (@HC _ W D A)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ h _ => separate_hc h,fun _ h _ _ => replace_hc h⟩
  · intro σ ζ _
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    let x := σ 0
    let y := σ 1
    intro t
    refine Subtype.ext (ext (fun z => ⟨?_,?_⟩))
    · intro h
      exact (t ⟨_,x.property.down h⟩).mp h
    intro h
    exact (t ⟨_,y.property.down h⟩).mpr h
  · intro σ ζ _
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact ⟨⟨_,num_hc _ A.raw.zero⟩,fun z => zero A z.val⟩
  · intro σ ζ _
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    let x := σ 0
    let y := σ 1
    exact ⟨⟨_,x.property.double y.property⟩,fun z =>
      (mem_double _ _ z.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  · intro σ ζ _
    simp (disch := decide) only [unionAx,bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    let x := σ 0
    obtain ⟨b,l,e⟩ := x.property.union
    refine ⟨⟨_,l⟩,fun z => (e _).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,h,p⟩
      exact ⟨⟨y,x.property.down h⟩,h,p⟩
    rintro ⟨y,h,p⟩
    exact ⟨_,h,p⟩
  · intro σ ζ _
    refine ⟨⟨_,omega_hc _⟩,(Head.inductive_real 0 (by decide) (by decide)).mpr ?_⟩
    rw [update_self]
    exact (Core.inductive_iff (core_hc A).down _).mpr (least A).1
  intro σ ζ _
  simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
  let x := σ 0
  rintro ⟨y,h⟩
  obtain ⟨z,k,u⟩ := regular x.val ⟨_,h⟩
  exact ⟨⟨_,x.property.down k⟩,k,fun t => u t.val⟩

theorem head_hc (A : Arithmetic W D) : Graph.HC (Restrict (@HC _ W D A)) := by
  rintro w h a ⟨x,p⟩
  change w.val = omega A at h
  obtain ⟨f,t,q⟩ := a.property.surj ⟨_,p⟩
  let B := (core_hc A).window
  let g : HObj A := ⟨f,t⟩
  refine ⟨g,(B.onDomain g w).mpr ?_,?_⟩
  · change Graph.OnDomain (V A) f w.val
    rw [h]
    exact q.1
  intro y
  constructor
  · intro m
    obtain ⟨i,k⟩ := (q.2 _).mp m
    exact ⟨⟨i,(omega_hc A).down (q.1.domain k)⟩,(B.entry _ _ _).mpr k⟩
  rintro ⟨i,k⟩
  exact (q.2 _).mpr ⟨_,(B.entry _ _ _).mp k⟩

theorem head_choice (A : Arithmetic W D) : Graph.Choice (Restrict (@HC _ W D A)) := by
  intro a e
  let P (x y : Obj A) := Letters.Select (fun z => mem z x) y
  have d : Binary P := by
    intro X Γ x y k t
    exact select_def (R := fun u z => mem z (x u)) t (fun {_ _} _ m {_} h => Def.mem h (k.comp m))
  have u (x) (m : mem x a.val) : ∃ y, P x y := by
    obtain ⟨y,k⟩ := e ⟨_,a.property.down m⟩ m
    exact select (R := fun z => mem z x) (fun h => Def.mem h (.const (a.property.down m).inside))
      ⟨_,y.property.inside,k⟩
  obtain ⟨f,t,g,l⟩ := a.property.function d
    (fun _ _ _ _ p q => Letters.Select.single p q)
    (fun _ _ h p => (a.property.down h).down p.2.1) u
  let B := (core_hc A).window
  refine ⟨⟨f,t⟩,(B.onDomain _ _).mpr g,fun x y m => ?_⟩
  exact ((l _ _).mp ((B.entry _ _ _).mp m)).2.2.1

#print axioms head
#print axioms head_hc
#print axioms head_choice

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
