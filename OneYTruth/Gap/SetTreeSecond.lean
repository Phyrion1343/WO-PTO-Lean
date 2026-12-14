import OneYTruth.Gap.SetTreeDichotomy
import OneYTruth.Gap.SetTreePhase
import OneYTruth.Gap.NameIso

/-!
# Second background of §8.1

The head and its height are sets of the constructible universe.
All data outside the head will be constructed using separation with
constructible parameters.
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


open Thin.HeadClock
namespace SecondCase

def rel (a b : Obj A) (i : ℕ) (x y : Model A) :=
  match i with
  | 3 => x.val = b
  | 5 => x.val = a
  | 9 => HC x.val
  | _ => V A i x.val y.val

theorem wide {s : Bool} {p : Formula} (m : Matrix s p) : Matrix false p := by
  induction m with
  | eq i j => exact .eq _ _
  | mem i j => exact .mem _ _
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh
  | exists' i _ _ ih => exact .exists' _ rfl ih
  | bd i j n _ ih => exact .bd _ _ n ih

theorem pure {p : Formula} (m : Matrix true p) (σ : ℕ → Model A)
    (ζ : ℕ → Model A → Prop) :
    p.Real (rel a b) (fun _ => True) σ ζ ↔ p.Real (Restrict L) (fun _ => True) σ ζ := by
  exact m.absolute (V := rel a b) (T := Restrict L)
    (Function.Embedding.refl _) (fun _ _ => Iff.rfl)
    (fun _ z _ => ⟨z,rfl⟩) (fun _ => rfl)

theorem union_L (k : L a) : ∃ b, L b ∧ ∀ z, mem z b ↔ ∃ u, mem u a ∧ mem z u := by
  obtain ⟨_,b,_,_,s,h⟩ := k
  have d : Unary (fun z => ∃ u, mem u a ∧ mem z u) :=
    fun t => exMem (Term.const (s.member h)) fun _ m _ u => Def.mem (t.comp m) u
  obtain ⟨_,l,e⟩ := d.separate s.inside
  exact ⟨_,l,fun z => (e z).trans (and_iff_right_of_imp fun ⟨_,m,n⟩ =>
    s.trans _ (s.trans _ h _ m) _ n)⟩

theorem omega_Lleast (a b : Obj A) : Head.Omega (rel a b) ⟨_,omega_L A⟩ := by
  have t (x : Model A) : Head.Inductive (rel a b) x ↔ Head.Inductive (V A) x.val :=
    Core.inductive_iff (core_L _).down _
  exact ⟨(t _).mpr (least A).1,fun x m y k => (least A).2 _ ((t _).mp m) _ k⟩

theorem base (a b : Obj A) (p : Formula) (q : Basic true p) :
    Valid (rel a b) (fun _ => True) p := by
  intro σ ζ _
  cases q with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    intro t
    refine Subtype.ext (ext (fun z => ⟨?_,?_⟩))
    · intro h
      exact (t ⟨_,(σ 0).property.down h⟩).mp h
    intro h
    exact (t ⟨_,(σ 1).property.down h⟩).mpr h
  | empty =>
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact ⟨⟨_,num_L _ A.raw.zero⟩,fun z => zero A z.val⟩
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    exact ⟨⟨_,(σ 0).property.double (σ 1).property⟩,fun z =>
      (mem_double _ _ z.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
  | union =>
    simp (disch := decide) only [unionAx,bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    obtain ⟨b,l,e⟩ := union_L (σ 0).property
    refine ⟨⟨_,l⟩,fun z => (e _).trans ⟨?_,?_⟩⟩
    · rintro ⟨y,h,p⟩
      exact ⟨⟨y,(σ 0).property.down h⟩,h,p⟩
    rintro ⟨y,h,p⟩
    exact ⟨_,h,p⟩
  | infinity =>
    refine ⟨⟨_,omega_L _⟩,(Head.inductive_real 0 (by decide) (by decide)).mpr ?_⟩
    rw [update_self]
    exact (omega_Lleast a b).1
  | reg =>
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
    rintro ⟨y,h⟩
    obtain ⟨z,k,u⟩ := regular (σ 0).val ⟨_,h⟩
    exact ⟨⟨_,(σ 0).property.down k⟩,k,fun t => u t.val⟩
  | sep m f =>
    refine (real_select f).mpr ?_
    obtain ⟨y,h⟩ := separation A (wide m) σ ζ
    exact ⟨_,fun z => (h z).trans (and_congr Iff.rfl (pure m _ _).symm)⟩

def copy (a b : Obj A) : HObj A ≃ Old (rel a b) where
  toFun x := ⟨⟨_,x.property.inside⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem faithful (a b : Obj A) (x y : HObj A) :
    Mem (Restrict HC) x y ↔ Mem (part (rel a b)) (copy a b x) (copy a b y) := Iff.rfl

structure Data (a b : Obj A) : Prop where
  large : First a
  carrier : L b
  exact : ∀ x, mem x b ↔ HC x

namespace Data
variable (p : Data a b)

noncomputable def head (p : Data a b) : HeadData (rel a b) where
  base := base a b
  carrier := ⟨_,p.carrier⟩
  height := ⟨_,ord_L p.large.ord⟩
  omega := ⟨_,omega_L _⟩
  nameA _ := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  nameHeight _ := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  nameOmega _ := ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  old x := (p.exact _).symm
  trans := fun _ m _ n => (p.exact _).mpr (((p.exact _).mp m).down n)
  least := omega_Lleast a b
  numbers _ := Iff.rfl
  shared := omega_hc _
  ordinals x := (p.large.spec _).trans
    (and_congr Iff.rfl ((core_L A).window.ordinal x).symm)
  model := iso_head (copy a b) (faithful a b) (Relative.head A)

theorem choice (a b : Obj A) : Graph.Choice (part (rel a b)) :=
  iso_ac (copy a b) (faithful a b) ⟨_,omega_hc A⟩ (head_choice A)

theorem hc (a b : Obj A) : Graph.HC (part (rel a b)) :=
  iso_hc (copy a b) (faithful a b) (head_hc A) (fun _ t => t)

theorem vl (a b : Obj A) : Constructible checks (part (rel a b)) :=
  iso_vl (copy a b) (faithful a b) ⟨_,omega_hc A⟩ (Relative.constructible A)

theorem no : ¬∃ f, Graph.Surj (rel a b) f p.head.omega p.head.height := by
  rintro ⟨f,t,e⟩
  let B := (core_L A).window
  refine p.large.no_surj f.property ⟨(B.onDomain f p.head.omega).mp t,?_⟩
  intro y
  constructor
  · intro m
    let u : Model A := ⟨y,(ord_L p.large.ord).down m⟩
    obtain ⟨i,k⟩ := (e u).mp m
    exact ⟨_,(B.entry _ i u).mp k⟩
  rintro ⟨i,k⟩
  obtain ⟨l,w⟩ := coords f.property k
  exact (e ⟨y,w⟩).mpr ⟨⟨i,l⟩,(B.entry _ _ _).mpr k⟩

#print axioms head
#print axioms no
#print axioms vl
end Data
end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
