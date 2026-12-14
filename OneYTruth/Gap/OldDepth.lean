import OneYTruth.Gap.OldDepthDef

/-! Existence of a depth is proved by excluding a least counterexample
inside a parse tree. The minimum defining the depth is taken over the
model's own natural numbers. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldSyntax
open Reduct Function OldDef Parse
open NameCode (pos pos_inj pos_bump pos_mem)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {f p q a b c x y d : Old V} {n m i j : Num V} {u v : ℕ}


theorem close (H : HeadData V) (l : Safe (part V) d) (f b : Old V)
    (p : ∀ y, Child (part V) f y →
      ∃ e, Mem (part V) e b ∧ Graph.Entry (part V) d y e) : Bound (part V) f b := by
  obtain ⟨g,h⟩ := NatPlus.extend H.model d f b
  refine ⟨g,?_,(h _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro x a m y t
  have aux : ∃ e, Mem (part V) e a ∧ Graph.Entry (part V) d y e := by
    rcases (h _ _).mp m with k|⟨rfl,rfl⟩
    · exact l _ _ k _ t
    exact p _ t
  obtain ⟨e,lt,r⟩ := aux
  exact ⟨_,lt,(h _ _).mpr (.inl r)⟩

theorem leaf_bound (H : HeadData V) (h : Node (part V) f a u p) (l : u < 2) :
    Bound (part V) f (pos H (zNum H)) := by
  apply close H (d:=obj H (zero H))
  · exact fun _ _ ⟨z,m,_⟩ => (empty H z m).elim
  intro y e
  rcases e with ⟨_,q|q|⟨_,q,_⟩⟩ <;> have := (same H h q).2.1 <;> omega

theorem unary (H : HeadData V) (h : Node (part V) f a u p)
    (e : u = 2 ∨ u = 4) (r : Bound (part V) p (pos H i)) :
    Bound (part V) f (pos H (bump H i)) := by
  obtain ⟨d,l,t⟩ := r
  apply close H l
  intro y w
  rcases w with ⟨_,q|q|⟨_,q,_⟩⟩
  · obtain rfl := (same H h q).2.2
    exact ⟨_,(pos_bump H i _).mpr (.inr rfl),t⟩
  · obtain rfl := (same H h q).2.2
    exact ⟨_,(pos_bump H i _).mpr (.inr rfl),t⟩
  have := (same H h q).2.1
  omega


theorem merge (H : HeadData V) (r : Bound (part V) x a) (s : Bound (part V) y b) :
    ∃ d, Safe (part V) d ∧ Graph.Entry (part V) d x a ∧ Graph.Entry (part V) d y b := by
  obtain ⟨g,l,t⟩ := r
  obtain ⟨h,k,w⟩ := s
  obtain ⟨z,e⟩ := Parse.Descent.join_obj H.model.union H.model.pair g h
  have both (i j) : Graph.Entry (part V) z i j ↔
      Graph.Entry (part V) g i j ∨ Graph.Entry (part V) h i j := by
    constructor
    · rintro ⟨u,m,p⟩
      exact ((e _).mp m).imp (fun a => ⟨_,a,p⟩) (fun a => ⟨_,a,p⟩)
    rintro (⟨u,m,p⟩|⟨u,m,p⟩)
    · exact ⟨_,(e _).mpr (.inl m),p⟩
    exact ⟨_,(e _).mpr (.inr m),p⟩
  refine ⟨z,?_,(both _ _).mpr (.inl t),(both _ _).mpr (.inr w)⟩
  intro i j m u p
  rcases (both _ _).mp m with q|q
  · obtain ⟨_,a,b⟩ := l _ _ q _ p
    exact ⟨_,a,(both _ _).mpr (.inl b)⟩
  obtain ⟨_,a,b⟩ := k _ _ q _ p
  exact ⟨_,a,(both _ _).mpr (.inr b)⟩

theorem fork_bound (H : HeadData V) (h : Node (part V) f a 3 p)
    (e : Graph.Pair (part V) p x y) (r : Bound (part V) x (pos H i))
    (s : Bound (part V) y (pos H j)) {k : Num V}
    (li : cast H i < cast H k) (lj : cast H j < cast H k) :
    Bound (part V) f (pos H k) := by
  obtain ⟨d,l,t,w⟩ := merge H r s
  apply close H l
  intro z b
  rcases b with ⟨_,q|q|⟨_,q,_,_,u,v⟩⟩
  · have := (same H h q).2.1; contradiction
  · have := (same H h q).2.1; contradiction
  obtain rfl := (same H h q).2.2
  obtain ⟨rfl,rfl⟩ := e.injective u
  rcases v with rfl|rfl
  · exact ⟨pos H i,li,t⟩
  exact ⟨pos H j,lj,w⟩

theorem climb (H : HeadData V) (g : Good (part V) d f)
    (all : ∀ x, Child (part V) f x → HasBound H x) : HasBound H f := by
  obtain ⟨_,_,_,k⟩ := g
  rcases k with ⟨h|h,_⟩|⟨h,_⟩|⟨h,x,y,p,_⟩|⟨h,_⟩
  · exact ⟨_,leaf_bound H h (by decide)⟩
  · exact ⟨_,leaf_bound H h (by decide)⟩
  · obtain ⟨i,r⟩ := all _ (child_neg h)
    exact ⟨_,unary H h (.inl rfl) r⟩
  · obtain ⟨i,r⟩ := all _ (child_left h p)
    obtain ⟨j,s⟩ := all _ (child_right h p)
    have l (n : Num V) : cast H n < cast H (bump H n) := bump_gt H n
    rcases le_total (cast H i) (cast H j) with q|q
    · exact ⟨_,fork_bound H h p r s (q.trans_lt (l _)) (l _)⟩
    exact ⟨_,fork_bound H h p r s (l _) (q.trans_lt (l _))⟩
  obtain ⟨i,r⟩ := all _ (child_ex h)
  exact ⟨_,unary H h (.inr rfl) r⟩

theorem exists_bound (H : HeadData V) (l : Well (part V) f a) : HasBound H f := by
  obtain ⟨_,d,m,g⟩ := l
  have obs : BoundedDef.Term {BoundedDef.old} (BoundedDef.old (V:=V)) := .inl rfl
  have bad : BoundedDef.Def V {BoundedDef.old}
      (fun x : Old V => Mem (part V) x d ∧ ¬HasBound H x) :=
    (BoundedDef.Def.mem obs (BoundedDef.Term.const d.val)).and
      (hasBound_ambient (h:=id) H obs).neg
  obtain ⟨z,b,s⟩ := bad.separate H H.carrier fun x => (H.old _).mp x.property
  by_contra no
  apply Parse.Descent.no_descent H z ⟨f.val,(s _).mpr ⟨m,no⟩⟩
  intro u t
  let x : Old V := ⟨u,(H.old _).mpr (b _ t)⟩
  obtain ⟨mx,q⟩ := (s x).mp t
  by_contra fail
  apply q
  apply climb H (g _ mx)
  intro y h
  by_contra n
  have mem := (s y).mpr ⟨child_mem H (g _ mx) h,n⟩
  rcases child_path H h with r|r
  · exact fail (.inl ⟨_,mem,r⟩)
  exact fail (.inr ⟨_,mem,r⟩)

theorem depth_exists (H : HeadData V) (l : Well (part V) f (pos H n)) :
    ∃ d, Depth H n f d := by
  have t : BoundedDef.Def V {fun n : Num V => n.val} (fun i => Bound (part V) f (pos H i)) :=
    bound_ambient (h:=fun _ => f) (r:=id) H (BoundedDef.Term.const _) (.inl rfl)
  obtain ⟨i,b,q⟩ := choose_min H (BoundedDef.numbers H) t (exists_bound H l)
  exact ⟨i,l,b,q⟩

theorem Depth.unique (h : Depth H n f i) (g : Depth H m f j) : i = j := by
  have e : cast H i = cast H j :=
    le_antisymm (le_of_not_gt fun l => h.2.2 j l g.2.1)
      (le_of_not_gt fun l => g.2.2 i l h.2.1)
  exact pos_inj (congrArg (obj H) e)

theorem Depth.earlier (h : Depth H n f i) (r : Child (part V) f x) (g : Depth H m x j) :
    cast H j < cast H i := by
  obtain ⟨c,l,t⟩ := h.2.1
  obtain ⟨_,mem,q⟩ := l _ _ t x r
  obtain ⟨a,rfl,lt⟩ := pos_mem H _ mem
  exact lt_of_le_of_lt (le_of_not_gt fun e => g.2.2 a e ⟨c,l,q⟩) lt

theorem Depth.lower (h : Depth H n f i) (r : Child (part V) f x)
    (g : Well (part V) x (pos H m)) : ∃ j, Depth H m x j ∧ cast H j < cast H i := by
  obtain ⟨j,d⟩ := depth_exists H g
  exact ⟨j,d,h.earlier r d⟩

theorem depth_unique (H : HeadData V) (l : Well (part V) f (pos H n)) :
    ∃! i, Depth H n f i := by
  obtain ⟨i,h⟩ := depth_exists H l
  exact ⟨i,h,fun _ d => d.unique h⟩

#print axioms depth_unique
#print axioms Depth.earlier
end OmegaY.PTO.Gap.Thin.HeadClock.OldSyntax
