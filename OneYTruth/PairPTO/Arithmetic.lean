import Mathlib.Computability.Primrec.List

/-!
# Arithmetical closure on standard natural numbers

The second-order part is a collection of subsets of ℕ. All other types
are shorthand for coded sets, including graph codes. The constructors
below allow only primitive recursive tests and pullbacks, Boolean
operations and number quantification over coded data. This is an
ω-model argument. It does not provide derivations in a formal calculus.
-/
namespace OneY.PairPTO
open Encodable

def Contains (S : Set (Nat → Prop)) {A : Type} [Primcodable A] (p : A → Prop) : Prop :=
  ∃ U ∈ S, ∀ a : A, U (encode a) ↔ p a

structure Ideal where
  sets : Set (Nat → Prop)
  basic : ∀ {A : Type} [Primcodable A] {p : A → Prop}, PrimrecPred p → Contains sets p
  pull : ∀ {A B : Type} [Primcodable A] [Primcodable B] {p : B → Prop} {f : A → B},
    Contains sets p → Primrec f → Contains sets (fun a => p (f a))
  conj : ∀ {A : Type} [Primcodable A] {p q : A → Prop},
    Contains sets p → Contains sets q → Contains sets (fun a => p a ∧ q a)
  neg : ∀ {A : Type} [Primcodable A] {p : A → Prop},
    Contains sets p → Contains sets (fun a => ¬ p a)
  project : ∀ {A B : Type} [Primcodable A] [Primcodable B] {p : A → B → Prop},
    Contains sets (fun z : A × B => p z.1 z.2) → Contains sets (fun x => ∃ y, p x y)

namespace Ideal
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
variable {M : Ideal} {P Q : A → Prop}

def Has (M : Ideal) (P : A → Prop) : Prop := Contains M.sets P

theorem has_nat (M : Ideal) (p : Nat → Prop) : M.Has p ↔ p ∈ M.sets := by
  constructor
  · rintro ⟨U,h,e⟩
    have eq : U = p := funext fun n => propext (e n)
    exact eq ▸ h
  · exact fun h => ⟨p,h,fun _ => Iff.rfl⟩

theorem pr (M : Ideal) (h : PrimrecPred P) : M.Has P := M.basic h

theorem Has.of_eq (h : M.Has P) (e : ∀ x, P x ↔ Q x) : M.Has Q :=
  (show P = Q from funext fun a => propext (e a)) ▸ h

theorem Has.comp {f : B → A} (h : M.Has P) (hf : Primrec f) :
    M.Has (fun x => P (f x)) := M.pull h hf

theorem Has.and (h : M.Has P) (g : M.Has Q) : M.Has (fun x => P x ∧ Q x) := M.conj h g

theorem Has.not (h : M.Has P) : M.Has (fun x => ¬ P x) := M.neg h

theorem Has.or (h : M.Has P) (g : M.Has Q) : M.Has (fun x => P x ∨ Q x) :=
  (h.not.and g.not).not.of_eq (fun _ => by tauto)

theorem Has.imp (h : M.Has P) (g : M.Has Q) : M.Has (fun x => P x → Q x) :=
  (h.not.or g).of_eq (fun _ => by tauto)

theorem ex (M : Ideal) {P : A → B → Prop} (h : M.Has (fun z : A × B => P z.1 z.2)) :
    M.Has (fun x => ∃ y, P x y) := M.project (p := P) h

theorem all (M : Ideal) {P : A → B → Prop} (h : M.Has (fun z : A × B => P z.1 z.2)) :
    M.Has (fun x => ∀ y, P x y) :=
  (M.ex (P := fun x y => ¬ P x y) h.not).not.of_eq (fun _ => by simp)

theorem ex_nat (M : Ideal) {P : A → Nat → Prop} (h : M.Has (fun z : A × Nat => P z.1 z.2)) :
    M.Has (fun x => ∃ y, P x y) := M.ex (P := P) h

theorem all_nat (M : Ideal) {P : A → Nat → Prop} (h : M.Has (fun z : A × Nat => P z.1 z.2)) :
    M.Has (fun x => ∀ y, P x y) := M.all (P := P) h

def Fun (M : Ideal) (f : A → B) : Prop := M.Has (fun z : A × B => f z.1 = z.2)

def WO (M : Ideal) (L : Nat → Nat → Prop) : Prop :=
  ¬ ∃ f : Nat → Nat, M.Fun f ∧ ∀ j, L (f (j+1)) (f j)

theorem prfun (M : Ideal) {f : A → B} (h : Primrec f) : M.Fun f :=
  M.pr (Primrec.eq.comp (h.comp Primrec.fst) Primrec.snd)

theorem Fun.comp {g : B → C} {f : A → B} (hg : M.Fun g) (hf : M.Fun f) :
    M.Fun (fun x => g (f x)) := by
  unfold Fun at *
  apply Has.of_eq (P := fun z : A × C => ∃ y, f z.1 = y ∧ g y = z.2)
  · apply M.ex
    exact (hf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).and
      (hg.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  · intro z
    simp

theorem Fun.precomp {g : B → C} {f : A → B} (hg : M.Fun g) (hf : Primrec f) :
    M.Fun (fun x => g (f x)) := hg.comp (M.prfun hf)

theorem Fun.postcomp {g : A → B} {f : B → C} (hg : M.Fun g) (hf : Primrec f) :
    M.Fun (fun x => f (g x)) := (M.prfun hf).comp hg

theorem Fun.pair {f : A → B} {g : A → C} (hf : M.Fun f) (hg : M.Fun g) :
    M.Fun (fun x => (f x,g x)) := by
  unfold Fun at *
  have h := (hf.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd) :
    Primrec (fun z : A × B × C => (z.1,z.2.1)))).and
      (hg.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  exact h.of_eq (fun z => by simp [Prod.ext_iff])

end Ideal
end OneY.PairPTO
