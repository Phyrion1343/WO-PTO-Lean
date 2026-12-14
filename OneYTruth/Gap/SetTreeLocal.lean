import OneYTruth.Gap.SetTreeCore

/-!
# Partial truth via restrictions of the ambient solution

The restriction is used only in the verification. The formulas
which construct the local tables use their own Tarski clauses.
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

open Parse
namespace Cuts
variable {s x y n p : Obj A}
theorem tag_unique {k j : ℕ} {c : Obj A}
    (l : Check.NatAt (V A) k c) (r : Check.NatAt (V A) j c) : k = j := by
  induction k generalizing j c with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨x,_,e⟩ := r
      exact (l x ((e x).mpr (.inr rfl))).elim
  | succ k ih =>
    obtain ⟨x,m,e⟩ := l
    have u := (e x).mpr (.inr rfl)
    cases j with
    | zero => exact (r _ u).elim
    | succ j =>
      obtain ⟨y,w,q⟩ := r
      have xy : x = y := by
        by_contra ne
        have xy := ((q x).mp u).resolve_right ne
        have yx := ((e y).mp ((q y).mpr (.inr rfl))).resolve_right (Ne.symm ne)
        exact irrefl x ((omega_ord A).2 x (numerals m) y yx x xy)
      subst y
      exact congrArg Nat.succ (ih m w)

theorem node_unique {k j : ℕ} {m q : Obj A}
    (l : Node (V A) f n k p) (r : Node (V A) f m j q) : n = m ∧ k = j ∧ p = q := by
  obtain ⟨_,_,a,b,c⟩ := l
  obtain ⟨_,_,x,y,z⟩ := r
  obtain ⟨e,rfl⟩ := a.injective x
  obtain ⟨rfl,u⟩ := b.injective y
  exact ⟨e,tag_unique c z,u⟩

theorem args {k : ℕ} (g : Parse.Good (V A) b f) (h : Node (V A) f n k p) :
    Args (V A) b n p k := by
  obtain ⟨m,q,_,u⟩ := g
  rcases u with ⟨l|l,y⟩|⟨l,y⟩|⟨l,y⟩|⟨l,y⟩ <;>
    obtain ⟨rfl,rfl,rfl⟩ := node_unique h l <;> exact y

theorem move (g : Parse.Good (V A) b f) (m : Mem (V A) v d)
    (four : ∀ u, Mem (V A) u b → Below u f → Agree (V A) d t s u)
    (six : ∀ u, Mem (V A) u b → Below u f → Agree (V A) d t s u)
    (eval : Eval (V A) a d t f v n) : Eval (V A) a d s f v n := by
  obtain ⟨q,r⟩ := eval
  refine ⟨q,?_⟩
  rcases r with u|u|⟨k,h⟩|⟨k,i,j,h,l,r⟩|⟨k,x,w,u,e,l,r⟩
  · exact .inl u
  · exact .inr (.inl u)
  · have child : Child (V A) b n q := args g k
    exact .inr (.inr (.inl ⟨k,fun z => h ((four _ child.1
      (payload k) _ m).mpr z)⟩))
  · have fork : Fork (V A) b n q := args g k
    obtain ⟨i',j',h',l',r'⟩ := fork
    obtain ⟨rfl,rfl⟩ := h.injective h'
    exact .inr (.inr (.inr (.inl ⟨k,i,j,h,
      (six _ l'.1 ((pair_down h).1.trans (payload k)) _ m).mp l,
      (six _ r'.1 ((pair_down h).2.trans (payload k)) _ m).mp r⟩)))
  · have quant : Quant (V A) b n q := args g k
    obtain ⟨_,_,p,_⟩ := quant
    exact .inr (.inr (.inr (.inr ⟨k,x,w,u,e,l,(four _ p (payload k) _ e).mp r⟩)))



theorem move_iff (g : Parse.Good (V A) b f) (m : mem v d)
    (e : ∀ x, mem x b → Below x f → Agree (V A) d t s x) :
    Eval (V A) a d t f v n ↔ Eval (V A) a d s f v n :=
  ⟨move g m e e,move g m (fun _ h p => (e _ h p).rev) (fun _ h p => (e _ h p).rev)⟩

def Slice (t b s : Obj A) :=
  ∀ z, mem z s ↔ mem z t ∧ ∃ f v, z = pair f v ∧ mem f b

theorem slice_def {p : X → Obj A} (t : Obj A) (h : Expr Γ p) (l : Expr Γ q) :
    Def A Γ (fun x => Slice t (p x) (q x)) := by
  refine allObj ?_
  intro Y Δ π m z a
  refine (a.expr.mem (l.comp m)).iff ((a.expr.mem (Expr.const _ _)).and (exObj ?_))
  intro Z Θ ρ u x d
  refine exObj ?_
  intro T Λ τ w y e
  let r := u.trans w
  exact ((a.expr.comp r).eq ((d.expr.comp w).pair e.expr)).and
    ((d.expr.comp w).mem (h.comp (m.trans r)))

theorem Slice.entry (q : Slice t b s) (l : mem f b) :
    Graph.Entry (V A) s f v ↔ Graph.Entry (V A) t f v := by
  rw [entry_iff,entry_iff,q]
  exact and_iff_left ⟨_,_,rfl,l⟩

theorem Slice.part (q : Slice t b s) (r : RowTest (V A) a d t)
    (h : Tree (V A) b) : Part (V A) a d b s := by
  refine ⟨h,?_,?_⟩
  · intro z m
    obtain ⟨u,f,v,rfl,l⟩ := (q _).mp m
    obtain ⟨n,p,o,j,_⟩ := r.admits (entry_iff.mpr u)
    exact ⟨_,_,_,pair_iff.mpr rfl,l,p,o,j⟩
  intro f v n m u
  have w : Admissible (V A) d f v n := ⟨u.1,u.2.1,u.2.2,b,m,h⟩
  exact (q.entry m).trans ((r.2.2 _ _ _ w).trans
    (move_iff (h _ m) u.1 (fun _ u _ _ _ => (q.entry u).symm)))

theorem agreement (r : RowTest (V A) a d t) (q : Part (V A) a d b s) :
    ∀ f, mem f b → Agree (V A) d t s f := by
  let P (f : Obj A) := mem f b → Agree (V A) d t s f
  have l : Property P := by
    intro X Γ f h
    refine (h.mem (Expr.const _ _)).imp (allObj ?_)
    intro Y Δ π m v u
    exact (u.expr.mem (Expr.const _ _)).imp
      (((Expr.const _ _).entry (h.comp m) u.expr).iff ((Expr.const _ _).entry (h.comp m) u.expr))
  refine Property.strong (P := P) l ?_
  intro f prev m v e
  have h {n} := move_iff (a := a) (n := n) (t := t) (s := s) (q.1 _ m) e
    (fun _ u b => prev _ b u)
  constructor
  · intro z
    obtain ⟨n,u⟩ := r.admits z
    exact (q.2.2 _ _ _ m ⟨e,u.2.1,u.2.2.1⟩).mpr (h.mp ((r.2.2 _ _ _ u).mp z))
  intro z
  obtain ⟨n,u⟩ := (q.admits z).2
  exact (r.2.2 _ _ _ ⟨e,u.2.1,u.2.2,b,m,q.1⟩).mpr (h.mpr ((q.2.2 _ _ _ m u).mp z))

theorem restrict_part (r : RowTest (V A) a d t) (q : Part (V A) a d b s) :
    Slice t b s := by
  intro z
  constructor
  · intro l
    obtain ⟨f,v,n,h,u,m⟩ := q.2.1 _ l
    exact ⟨(pair_iff.mp h).symm ▸ entry_iff.mp
      ((agreement r q _ u v m.1).mpr ⟨z,l,h⟩),_,_,pair_iff.mp h,u⟩
  rintro ⟨l,f,v,rfl,m⟩
  obtain ⟨n,u⟩ := r.admits (entry_iff.mpr l)
  exact entry_iff.mp ((agreement r q _ m v u.1).mp (entry_iff.mpr l))

theorem Slice.extend (q : Slice t b s) (r : RowTest (V A) a d t)
    (b₀ : Tree (V A) b) (h : Parse.Good (V A) b f) (i : Adjoin b f c)
    (l₀ : Truth.Grow (V A) a d f s g) : Slice t c g := by
  have m {v n} (p : ValidAt (V A) d f v n) :
      Eval (V A) a d s f v n ↔ Eval (V A) a d t f v n :=
    move_iff h p.1 (fun _ u _ _ _ => q.entry u)
  intro z
  refine (l₀ z).trans ?_
  constructor
  · rintro (k|⟨v,n,p,u,e⟩)
    · obtain ⟨l,x,y,rfl,o⟩ := (q _).mp k
      exact ⟨l,_,_,rfl,(i _).mpr (.inl o)⟩
    have w : Well (V A) f n := by
      refine ⟨u.2.2,c,(i _).mpr (.inr rfl),?_⟩
      intro x a
      rcases (i _).mp a with a|rfl
      · exact (b₀ _ a).mono (fun _ k => (i _).mpr (.inl k))
      exact h.mono (fun _ k => (i _).mpr (.inl k))
    have k := (r.2.2 _ _ _ ⟨u.1,u.2.1,w⟩).mpr ((m u).mp e)
    exact ⟨(pair_iff.mp p).symm ▸ entry_iff.mp k,_,_,pair_iff.mp p,(i _).mpr (.inr rfl)⟩
  rintro ⟨l,x,y,rfl,p⟩
  rcases (i _).mp p with k|rfl
  · exact .inl ((q _).mpr ⟨l,_,_,rfl,k⟩)
  obtain ⟨n,u⟩ := r.admits (entry_iff.mpr l)
  exact .inr ⟨_,_,pair_iff.mpr rfl,⟨u.1,u.2.1,u.2.2.1⟩,
    (m ⟨u.1,u.2.1,u.2.2.1⟩).mpr ((r.2.2 _ _ _ u).mp (entry_iff.mpr l))⟩

#print axioms restrict_part
#print axioms Slice.extend
end Cuts

end Build

end OmegaY.PTO.Gap.SetTree
