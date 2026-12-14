import OneYTruth.Gap.SetTreePlaced

/-!
# A single definable relation encoding finitely many Skolem requests

A candidate hull contains all internal numerals and is closed under
ordered pairing. Thus each finite family of witness requests may be
joined into one by tagging the input. Existence of a response is the
only demand on the hull at this stage.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

namespace Skolem

variable {M : Obj A → Prop} {R S : Obj A → Obj A → Prop}
  {P Q : (Obj A → Prop) → Prop} {x y r : Obj A}

structure Seed (M : Obj A → Prop) : Prop where
  sub : ∀ {x}, M x → L x
  numbers : ∀ n, M (num A n)
  pair : ∀ {x y}, M x → M y → M (SetTree.pair x y)

def Replies (M : Obj A → Prop) (R : Obj A → Obj A → Prop) :=
  ∀ x, M x → (∃ y, L y ∧ R x y) → ∃ y, M y ∧ R x y

def Stable (P : (Obj A → Prop) → Prop) :=
  ∃ R : Obj A → Obj A → Prop, Relation R ∧ ∀ M, Seed M → Replies M R → P M

theorem Stable.base (u : ∀ M, Seed M → P M) : Stable P :=
  ⟨fun _ _ => False,fun _ _ => Def.falsehood _ _,fun _ h _ => u _ h⟩

theorem Stable.request (r : Relation R) : Stable (fun M => Replies M R) :=
  ⟨_,r,fun _ _ e => e⟩

theorem Stable.imp (d : Stable P) (f : ∀ M, Seed M → P M → Q M) : Stable Q := by
  obtain ⟨r,h,k⟩ := d
  exact ⟨_,h,fun _ s m => f _ s (k _ s m)⟩

def Either (R S : Obj A → Obj A → Prop) (i y : Obj A) :=
  (∃ x, i = pair (tag₀ A) x ∧ R x y) ∨ (∃ x, i = pair (tag₁ A) x ∧ S x y)

theorem either_def (r : Relation R) (s : Relation S) : Relation (Either R S) := by
  intro X Γ i y h k
  refine Def.or (exObj ?_) (exObj ?_)
  · intro Y Δ π m x u
    exact ((h.comp m).eq ((Expr.const _ _).pair u.expr)).and (r u.expr (k.comp m))
  intro Y Δ π m x u
  exact ((h.comp m).eq ((Expr.const _ _).pair u.expr)).and (s u.expr (k.comp m))

theorem first (u : Seed M) (h : Replies M (Either R S)) : Replies M R := by
  rintro x m ⟨y,l,q⟩
  obtain ⟨z,k,w⟩ := h _ (u.pair (u.numbers A.raw.zero) m) ⟨_,l,.inl ⟨_,rfl,q⟩⟩
  rcases w with ⟨x',e,v⟩|⟨x',e,v⟩
  · obtain rfl := (pair_split e).2
    exact ⟨z,k,v⟩
  exact (tag₀₁ _ (pair_split e).1).elim

theorem second (u : Seed M) (h : Replies M (Either R S)) : Replies M S := by
  rintro x m ⟨y,l,q⟩
  obtain ⟨z,k,w⟩ := h _ (u.pair (u.numbers (A.raw.S A.raw.zero)) m) ⟨_,l,.inr ⟨_,rfl,q⟩⟩
  rcases w with ⟨x',e,v⟩|⟨x',e,v⟩
  · exact (tag₀₁ _ (pair_split e).1.symm).elim
  obtain rfl := (pair_split e).2
  exact ⟨z,k,v⟩

theorem Stable.and (p : Stable P) (q : Stable Q) : Stable (fun M => P M ∧ Q M) := by
  obtain ⟨r,h,k⟩ := p
  obtain ⟨s,l,t⟩ := q
  exact ⟨_,either_def h l,fun _ u w => ⟨k _ u (first u w),t _ u (second u w)⟩⟩

theorem stable_pair {P : Obj A → Obj A → Obj A → Prop}
    (d : ∀ {X : Type} {Γ : Ctx D X} {x y z : X → Obj A}, Expr Γ x → Expr Γ y → Expr Γ z →
      Def A Γ (fun u => P (x u) (y u) (z u))) :
    Stable (fun M => ∀ x y, M x → M y → (∃ z, L z ∧ P x y z) → ∃ z, M z ∧ P x y z) := by
  let R (p z : Obj A) := ∃ x y, p = pair x y ∧ P x y z
  have k : Relation R := by
    intro X Γ p z h l
    refine exObj ?_
    intro Y Δ π m x a
    refine exObj ?_
    intro Z Θ ρ n y b
    let t := m.trans n
    exact ((h.comp t).eq ((a.expr.comp n).pair b.expr)).and
      (d (a.expr.comp n) b.expr (l.comp t))
  refine ⟨R,k,?_⟩
  rintro M s r x y a b ⟨z,h,p⟩
  obtain ⟨z,k,u,v,e,q⟩ := r _ (s.pair a b) ⟨z,h,x,y,rfl,p⟩
  obtain ⟨rfl,rfl⟩ := pair_split e
  exact ⟨z,k,q⟩

def Extensional (M : Obj A → Prop) :=
  ∀ x y, M x → M y → (∀ z, M z → (mem z x ↔ mem z y)) → x = y

theorem stable_extensional (A : Arithmetic W D) : Stable (@Extensional _ W D A) := by
  have d := stable_pair (P := fun x y z : Obj A => ¬(mem z x ↔ mem z y))
    (fun h k u => ((u.mem h).iff (u.mem k)).neg)
  refine d.imp ?_
  intro M s r x y a b p
  apply ext
  intro z
  by_contra h
  have l : L z := by
    by_cases e : mem z x
    · exact (s.sub a).down e
    exact (s.sub b).down (Classical.byContradiction fun f => h (iff_of_false e f))
  obtain ⟨z,m,n⟩ := r _ _ a b ⟨z,l,h⟩
  exact n (p _ m)

def Saturated (M : Obj A → Prop) :=
  (∀ x y, M x → M y → ∃ z, M z ∧ Adjoin x y z) ∧
  (∀ x y, M x → M y → ∃ z, M z ∧ Union (V A) x y z)

theorem stable_saturated (A : Arithmetic W D) : Stable (@Saturated _ W D A) := by
  have m := stable_pair (P := @Adjoin _ W D A) (fun h k u => adjoin_def h k u)
  have n := stable_pair (P := @Union _ (V A)) (by
    intro X Γ x y z p q h
    refine allObj ?_
    intro Y Δ π t a b
    exact (b.expr.mem (h.comp t)).iff
      ((b.expr.mem (p.comp t)).or (b.expr.mem (q.comp t))))
  refine (m.and n).imp ?_
  intro M s h
  constructor
  · intro x y a b
    obtain ⟨z,k⟩ := adjoin x y
    exact h.1 _ _ a b ⟨_,(s.sub a).add (s.sub b) k,k⟩
  intro x y a b
  exact h.2 _ _ a b ((core_L A).join (s.sub a) (s.sub b))

#print axioms stable_extensional
#print axioms stable_saturated
end Skolem

end Build

end OmegaY.PTO.Gap.SetTree
