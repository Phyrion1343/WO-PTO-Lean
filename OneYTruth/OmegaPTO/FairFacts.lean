import OneYTruth.OmegaPTO.TableCopies
import OneYTruth.OmegaPTO.Minimum

/-! Positive, sparse, fair stages. Every atom is in physical coordinates.
The only closure imposed is downward closure on eligible keys within
the same band. A request never removes an existing atom. -/
namespace OmegaY.PTO.Fair
open Keys OneY.PairPTO

abbrev Facts (K : Nat) := Nat → Key K Nat → Nat → Nat → Prop

variable {K r n i j c u x y : Nat} {A : Facts K} {q t : Key K Nat}

structure Good (r n : Nat) (A : Facts K) : Prop where
  valid : ∀ {i q x y}, A i q x y → i < r ∧ Fits q x ∧ x < y ∧ y < n
  weak : ∀ {i q t x y}, A i q x y → Fits t x → t ≤ q → A i t x y

def seed (K r : Nat) : Facts K := fun i q x y => i < r ∧ Fits q x ∧ x = 0 ∧ y = 1

theorem seed_good (K r : Nat) : Good r 2 (seed K r) where
  valid := by rintro _ _ _ _ ⟨l,f,rfl,rfl⟩; exact ⟨l,f,by decide,by decide⟩
  weak := fun {_ _ _ _ _} ⟨l,_,e⟩ f _ => ⟨l,f,e⟩

inductive Base (A : Facts K) (i : Nat) (q : Key K Nat) (c u : Nat) : Nat → Key K Nat → Nat → Nat → Prop
  | retain {j x y : Nat} {t : Key K Nat} : A j t x y →
      Base A i q c u j (mapKey (old c u) t) (old c u x) (old c u y)
  | internal {j x y : Nat} {t : Key K Nat} : A j t x y → y < u → Base A i q c u j t x y
  | endpoint {j x : Nat} {t : Key K Nat} : A j t x u → Earlier j t i q → Base A i q c u j t x (old c u c)

def fire (A : Facts K) (i : Nat) (q : Key K Nat) (c u : Nat) : Facts K :=
  fun j v x y => Fits v x ∧ ∃ t, Base A i q c u j t x y ∧ v ≤ t

theorem Good.fire (h : Good r n A) (p : A i q c u) :
    Good r (n+(u-c)) (Fair.fire A i q c u) where
  valid := by
    rintro j t x y ⟨f,v,a,_⟩
    cases a with
    | retain e =>
      obtain ⟨l,_,d,b⟩ := h.valid e
      exact ⟨l,f,old_strict c u d,by unfold old; split <;> omega⟩
    | internal e _ =>
      obtain ⟨l,_,d,b⟩ := h.valid e
      exact ⟨l,f,d,by omega⟩
    | endpoint e _ =>
      obtain ⟨l,_,d,b⟩ := h.valid e
      rw [old_cut (h.valid p).2.2.1]
      exact ⟨l,f,d,by omega⟩
  weak := fun {_ _ _ _ _} ⟨_,v,a,l⟩ g e => ⟨g,v,a,e.trans l⟩

theorem Good.preserve (h : Good r n A) (e : A j t x y) :
    Fair.fire A i q c u j (mapKey (old c u) t) (old c u x) (old c u y) :=
  ⟨(fits_map_iff (old_strict _ _)).mpr (h.valid e).2.1,_,.retain e,le_rfl⟩

def Realizes (s : Scene K r) (n : Nat) (A : Facts K) :=
  s.Ready ∧ s.n = n ∧ ∀ ⦃j t x y⦄, A j t x y → s.R j t x y

theorem realizes_seed (K r : Nat) : Realizes (Scene.start K r) 2 (seed K r) := by
  refine ⟨Scene.start_ready _ _,rfl,?_⟩
  rintro j q x y ⟨l,f,rfl,rfl⟩
  exact Scene.weaken (Scene.start_ready _ _) (Scene.start_all _ _ _ l) f (le_high _)

theorem Realizes.extend {s : Scene K r} (h : Realizes s n A) (p : A i q c u) :
    ∃ a b, ∃ d : s.Two c u i q a b,
      Realizes (s.next d.cu i q a b) (n+(u-c)) (fire A i q c u) := by
  obtain ⟨a,b,d⟩ := Scene.pays h.1 (h.2.2 p)
  refine ⟨a,b,d,d.next_ready,congrArg (· + (u-c)) h.2.1,?_⟩
  rintro j v x y ⟨f,t,base,l⟩
  apply Scene.weaken d.next_ready _ f l
  cases base with
  | retain e => exact d.old_fact (h.2.2 e)
  | internal e y => exact d.inside_fact (h.2.2 e) y
  | endpoint e t => exact d.endpoint (h.2.2 e) t

end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Realizes.extend