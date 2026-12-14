import OneYTruth.Gap.SetTreeRepresent

/-!
# Internal ordinals and the trace of each level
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

abbrev Ord (x : Obj A) := Head.Ord (V A) x
abbrev Trans (x : Obj A) := Head.Trans (V A) x

theorem member_ord (p : Ord a) (h : mem b a) : Ord b :=
  (show Levels.Through (V A) a b from .inl h).ord p

theorem compare (a b : Obj A) (x : Ord a) (y : Ord b) :
    mem a b ∨ a = b ∨ mem b a := by
  let P (a : Obj A) := Ord a → ∀ b, Ord b → mem a b ∨ a = b ∨ mem b a
  have d : Property P := by
    intro X Γ i h
    refine h.ordinal.imp (allObj ?_)
    intro Y Δ π m j p
    let s := h.comp m
    exact p.expr.ordinal.imp ((s.mem p.expr).or ((s.eq p.expr).or (p.expr.mem s)))
  have step (a) (prev : ∀ i, mem i a → P i) : P a := by
    intro x
    let Q (b : Obj A) := Ord b → mem a b ∨ a = b ∨ mem b a
    have k : Property Q := by
      intro X Γ j p
      let s := Expr.const Γ a
      exact p.ordinal.imp ((s.mem p).or ((s.eq p).or (p.mem s)))
    refine Property.induct (P := Q) k ?_
    intro b t y
    by_cases p : mem a b
    · exact .inl p
    by_cases q : mem b a
    · exact .inr (.inr q)
    refine .inr (.inl (ext fun z => ⟨fun h => ?_,fun h => ?_⟩))
    · rcases prev _ h (member_ord x h) b y with l|e|s
      · exact l
      · exact (q (e ▸ h)).elim
      exact (q (x.1 _ h _ s)).elim
    rcases t _ h (member_ord y h) with s|e|l
    · exact (p (y.1 _ h _ s)).elim
    · exact (p (e.symm ▸ h)).elim
    exact l
  exact Property.induct (P := P) d step a x b y

theorem before_eq (a₀ : Levels.Before (V A) a c) (b₀ : Levels.Before (V A) b c) : a = b := by
  rcases a₀.2 _ b₀.1 with m|e
  · rcases b₀.2 _ a₀.1 with n|e
    · exact (strict a ((direct_below n).trans (direct_below m))).elim
    exact e
  exact e.symm

theorem before_mem (p : Levels.Before (V A) b a) (o : Ord a) (z : Obj A) :
    mem z a ↔ mem z b ∨ z = b :=
  ⟨p.2 _,fun h => h.elim (o.1 _ p.1 _) (fun e => e.symm ▸ p.1)⟩

theorem ordinal_next (h : Ord i) : ∃ j, Ord j ∧ Levels.Before (V A) i j := by
  obtain ⟨j,p⟩ := adjoin i i
  have tr : Trans j := by
    intro x m y n
    rcases (p _).mp m with l|rfl
    · exact (p _).mpr (.inl (h.1 _ l _ n))
    exact (p _).mpr (.inl n)
  refine ⟨j,⟨tr,?_⟩,(p _).mpr (.inr rfl),fun _ => (p _).mp⟩
  intro x m
  rcases (p _).mp m with l|rfl
  · exact h.2 _ l
  exact h.1

theorem omega_ord (A : Arithmetic W D) : Ord (omega A) := by
  constructor
  · intro x m y l
    obtain ⟨i,rfl⟩ := (numbers _ _).mp m
    obtain ⟨j,_,rfl⟩ := (below_num _ _ _).mp l
    exact (numbers _ _).mpr ⟨_,rfl⟩
  intro x m y l z n
  obtain ⟨i,rfl⟩ := (numbers _ _).mp m
  obtain ⟨j,u,rfl⟩ := (below_num _ _ _).mp l
  obtain ⟨k,v,rfl⟩ := (below_num _ _ _).mp n
  exact (lt_num _ _ _).mpr (A.linear.trans _ _ _ v u)

theorem omega_limit (A : Arithmetic W D) : ¬∃ j, Levels.Before (V A) j (omega A) := by
  rintro ⟨j,m,w⟩
  obtain ⟨i,rfl⟩ := (numbers _ _).mp m
  rcases w _ ((numbers A _).mpr ⟨A.raw.S i,rfl⟩) with h|e
  · exact A.linear.irrefl _ (A.linear.trans _ _ _ (A.lt_succ i) ((lt_num _ _ _).mp h))
  exact A.linear.irrefl _ (by simpa [injective A e] using A.lt_succ i)

theorem minimal {P : Obj A → Prop} (d : Property P)
    (p : ∃ i, Ord i ∧ P i) : ∃ i, Ord i ∧ P i ∧ ∀ j, mem j i → ¬P j := by
  obtain ⟨i,o,t⟩ := p
  obtain ⟨j,h,s⟩ := ordinal_next o
  obtain ⟨b,k⟩ := Property.separate (P := P) d j
  obtain ⟨z,m,v⟩ := regular b ⟨_,(k _).mpr ⟨s.1,t⟩⟩
  obtain ⟨l,u⟩ := (k _).mp m
  exact ⟨z,member_ord h l,u,fun x w n => v _ w ((k _).mpr ⟨h.1 _ l _ w,n⟩)⟩

theorem ordinal_mem (o : Ord i) (p : Ord j) (s : ∀ u, mem u i → mem u j)
    (l : ¬mem i j) : i = j := by
  rcases compare i j o p with h|e|n
  · exact (l h).elim
  · exact e
  exact (irrefl _ (s _ n)).elim

theorem FormulaOrdinal : Matrix false (ordSet 0) := by
  have t (n : ℕ) : Matrix false (transSet n) :=
    Val.all_matrix _ (Val.imp_matrix (.mem _ _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (.mem _ _))))
  exact .both (t _) (Val.all_matrix _ (Val.imp_matrix (.mem _ _) (t _)))

theorem inside_ord (tr : Trans a) (z : Parse.Inside (V A) a) :
    Head.Ord (Parse.inner (V A) a) z ↔ Ord z.val := by
  have m (x : Parse.Inside (V A) a) :
      Head.Trans (Parse.inner (V A) a) x ↔ Trans x.val := by
    refine ⟨fun h y l v t => ?_,fun h y l v t => h y.val l v.val t⟩
    have ly := tr _ x.property _ l
    exact h ⟨y,ly⟩ l ⟨v,tr _ ly _ t⟩ t
  exact and_congr (m z) ⟨fun h x l =>
    (m ⟨x,tr _ z.property _ l⟩).mp (h _ l),fun h x l => (m x).mpr (h _ l)⟩

#print axioms compare

end Build

end OmegaY.PTO.Gap.SetTree
