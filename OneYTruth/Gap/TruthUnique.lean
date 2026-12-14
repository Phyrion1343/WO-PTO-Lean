import OneYTruth.Gap.HistoryAbsolute

/-!
# Uniqueness of an internal satisfaction table

We compare two candidate tables on the same level using a bounded
separation on each supplied parse tree. A disagreement propagates to
one of the children, possibly with a different assignment. Set regularity
rules out a nonempty set of such nodes, even for nonstandard syntax.
-/
namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b : U}

namespace Parse

theorem tag_unique (H : HeadData V) {k j : ℕ} {c : U}
    (l : Check.NatAt V k c) (r : Check.NatAt V j c) : k = j := by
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
      obtain ⟨z,h,l⟩ := Check.in_omega H k
      obtain rfl := Check.unique H _ m h
      have xy : x = y := by
        by_contra ne
        have xy := ((q x).mp u).resolve_right ne
        have yx := ((e y).mp ((q y).mpr (.inr rfl))).resolve_right (Ne.symm ne)
        exact irreflexive H x ((omega_ord H).2 x ((H.numbers _).mp l) y yx x xy)
      subst y
      exact congrArg Nat.succ (ih m w)

theorem Node.unique (H : HeadData V) {k j : ℕ} {m q : U}
    (l : Node V f n k p) (r : Node V f m j q) : n = m ∧ k = j ∧ p = q := by
  obtain ⟨_,_,a,b,c⟩ := l
  obtain ⟨_,_,x,y,z⟩ := r
  obtain ⟨e,rfl⟩ := a.injective x
  obtain ⟨rfl,u⟩ := b.injective y
  exact ⟨e,tag_unique H c z,u⟩

theorem Node.down {k i : ℕ} {u : U} (h : Node V f n k p)
    (l : Parse.Descent.Path V i p u) : Parse.Descent.Path V (i+4) f u := by
  obtain ⟨_,_,a,b,_⟩ := h
  exact Parse.Descent.below a (.inr rfl) (Parse.Descent.below b (.inr rfl) l)

def Args (V : ℕ → U → U → Prop) (b n p : U) : ℕ → Prop
  | 0 | 1 => Leaf V n p
  | 2 => Child V b n p
  | 3 => Fork V b n p
  | 4 => Quant V b n p
  | _ => False

theorem Good.args (H : HeadData V) {k : ℕ} (g : Good V b f) (h : Node V f n k p) :
    Args V b n p k := by
  obtain ⟨m,q,_,u⟩ := g
  rcases u with ⟨l|l,y⟩|⟨l,y⟩|⟨l,y⟩|⟨l,y⟩ <;>
    obtain ⟨rfl,rfl,rfl⟩ := h.unique H l <;> exact y

end Parse

namespace Truth
open Parse

/-- Agreement is required on assignments in the valuation domain only. -/
def Agree (V : ℕ → U → U → Prop) (d t s f : U) :=
  ∀ v, Mem V v d → (Graph.Entry V t f v ↔ Graph.Entry V s f v)

theorem Agree.rev (e : Agree V d t s f) : Agree V d s t f :=
  fun v m => (e v m).symm

theorem Eval.move (H : HeadData V) (g : Good V b f) (m : Mem V v d)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Agree V d t s u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Agree V d t s u)
    (eval : Eval V a d t f v n) : Eval V a d s f v n := by
  obtain ⟨q,r⟩ := eval
  refine ⟨q,?_⟩
  rcases r with u|u|⟨k,h⟩|⟨k,i,j,h,l,r⟩|⟨k,x,w,u,e,l,r⟩
  · exact .inl u
  · exact .inr (.inl u)
  · have child : Child V b n q := g.args H k
    exact .inr (.inr (.inl ⟨k,fun z => h ((four _ child.1
      (k.down (i := 0) rfl) _ m).mpr z)⟩))
  · have fork : Fork V b n q := g.args H k
    obtain ⟨i',j',h',l',r'⟩ := fork
    obtain ⟨rfl,rfl⟩ := h.injective h'
    exact .inr (.inr (.inr (.inl ⟨k,i,j,h,
      (six _ l'.1 (k.down (i := 2) (Parse.Descent.below (k := 0) h (.inl rfl) rfl)) _ m).mp l,
      (six _ r'.1 (k.down (i := 2) (Parse.Descent.below (k := 0) h (.inr rfl) rfl)) _ m).mp r⟩)))
  · have quant : Quant V b n q := g.args H k
    obtain ⟨_,_,p,_⟩ := quant
    exact .inr (.inr (.inr (.inr ⟨k,x,w,u,e,l,(four _ p (k.down (i := 0) rfl) _ e).mp r⟩)))


theorem RowTest.admits (h : RowTest V a d t) (e : Graph.Entry V t f v) :
    ∃ n, Admissible V d f v n := by
  obtain ⟨z,m,p⟩ := e
  obtain ⟨u,w,n,q,g⟩ := h.2.1 _ m
  obtain ⟨rfl,rfl⟩ := p.injective q
  exact ⟨n,g⟩

theorem RowTest.climb (H : HeadData V) (h : RowTest V a d t)
    (k : RowTest V a d s) (g : Good V b f)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Agree V d t s u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Agree V d t s u) :
    Agree V d t s f := by
  intro v m
  constructor
  · intro e
    obtain ⟨n,z⟩ := h.admits e
    exact (k.2.2 _ _ _ z).mpr (Eval.move H g m four six ((h.2.2 _ _ _ z).mp e))
  intro e
  obtain ⟨n,z⟩ := k.admits e
  exact (h.2.2 _ _ _ z).mpr (Eval.move H g m (fun u p q => (four u p q).rev)
    (fun u p q => (six u p q).rev) ((k.2.2 _ _ _ z).mp e))

theorem separate_bad (H : HeadData V) (b d t s : U) :
    ∃ bad, ∀ x, Mem V x bad ↔ Mem V x b ∧ ¬Agree V d t s x := by
  let p := bounded 8 9 (.neg (iffF (Delta.entry 10 0 8) (Delta.entry 11 0 8)))
  have small : Matrix true p := by
    have l := Delta.entry_small (x := 0) (y := 8) (f := 10) (by unfold Delta.Clean; omega)
    have r := Delta.entry_small (x := 0) (y := 8) (f := 11) (by unfold Delta.Clean; omega)
    exact .bd _ _ (by decide) (.neg (.both (Val.Bounded.imp_small l r)
      (Val.Bounded.imp_small r l)))
  have fresh : ¬p.free false 2 := by
    simp [p,iffF,Formula.imp,Delta.entry,Delta.dbl,alt,bounded,bel,free]
  let σ : ℕ → U := update (update (update (fun _ => b) 9 d) 10 t) 11 s
  obtain ⟨z,h⟩ := separate H p small fresh σ
  refine ⟨z,fun x => ?_⟩
  simp (disch := first | (unfold Delta.Clean; omega) | decide) only
    [p,bounded,bel,Real,real_iffF,Delta.entry_real,update_self,update_of_ne,Mem,σ] at h
  simpa only [Agree,Mem,not_forall,exists_prop] using h x


theorem RowTest.agree (H : HeadData V) (h : RowTest V a d t)
    (k : RowTest V a d s) (l : Well V f n) : Agree V d t s f := by
  obtain ⟨_,b,m,g⟩ := l
  obtain ⟨bad,sep⟩ := separate_bad H b d t s
  by_contra no
  apply Parse.Descent.no_descent H bad ⟨f,(sep _).mpr ⟨m,no⟩⟩
  intro x z
  obtain ⟨p,q⟩ := (sep _).mp z
  by_contra fail
  apply q
  apply h.climb H k (g x p)
  · intro u l r
    exact Classical.byContradiction fun e => fail (.inl ⟨u,(sep _).mpr ⟨l,e⟩,r⟩)
  intro u l r
  exact Classical.byContradiction fun e => fail (.inr ⟨u,(sep _).mpr ⟨l,e⟩,r⟩)

theorem RowTest.subset (H : HeadData V) (h : RowTest V a d t)
    (k : RowTest V a d s) (z : U) (m : Mem V z t) : Mem V z s := by
  obtain ⟨f,v,n,p,l,_,w⟩ := h.2.1 _ m
  obtain ⟨u,g,q⟩ := (h.agree H k w v l).mp ⟨z,m,p⟩
  exact (Val.Bounded.pair_unique H q p) ▸ g

theorem row_unique (H : HeadData V) (h : RowTest V a d t)
    (k : RowTest V a v s) : d = v ∧ t = s := by
  have e := Check.ext H d v fun z => (h.1.1 z).trans (k.1.1 z).symm
  subst v
  exact ⟨rfl,Check.ext H _ _ fun z => ⟨h.subset H k z,k.subset H h z⟩⟩

#print axioms row_unique

end Truth
end OmegaY.PTO.Gap.Thin
