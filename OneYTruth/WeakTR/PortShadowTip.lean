import OneYTruth.WeakTR.PortShadowMarks

/-! The hidden suffix begins just after the retained prefix, including when it becomes empty. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

variable {arity : Obj A}

section
theorem Hides.tip (p : Hides D lib arity p₀ i v e p₁ f' l₁ y)
    (sp : Spine D d p₀ e p₁) (o : Preorder (lookup p₀) d)
    (q : Preorder (lookup p₁) e) (m : Register.Later w e)
    (k : Hidden D p₀ p₁ i w) :
    ∃ u, Tip D p₀ e p₁ i u ∧ ∃ b r f l, ∃ E : Class₂ A,
      y = Diagram b r f l ∧ Frame b r f l ∧
      Mirrored E lib arity v b r f l e p₁ f' l₁ ∧ Suffix E u b e := by
  obtain ⟨b,r,f,l,h,rfl,frm,j,c,t⟩ := p
  obtain ⟨u,z⟩ := c.all _ j
  have n := (c.ends z).2
  have g := ((t _).mp ⟨_,z⟩).2
  have y₀ : ∀ j v, Image h (zero A) j v → ¬mem v u :=
    fun j v t n => SetTree.zero A _ ((c.lt t z).mpr n)
  have cover : ∀ v, mem v e → mem v u ∨ ∃ j, Image h (zero A) j v := by
    intro v l
    rcases SetTree.Build.compare _ _ (member_ord q.ord n) (member_ord q.ord l)
      with x|x|x
    · exact .inr ((t v).mpr ⟨l,sp.hidden_suffix s o q m k l (.inl x) n g⟩)
    · subst v
      exact .inr ⟨_,z⟩
    exact .inl x
  refine ⟨u,⟨.inl n,?_,?_⟩,_,_,_,_,_,rfl,frm,c,c.low,c.single,
    fun p => c.ends p,c.all,fun p => y₀ _ _ p,cover,fun a b => c.lt a b⟩
  · intro j v t₀
    rcases cover v (sp.ends t₀).2 with l|r
    · exact l
    exact (((t v).mp r).2.not_visible s sp o q t₀).elim
  intro v h
  constructor
  · intro p
    obtain ⟨_,r⟩ := (t v).mpr ⟨h,p⟩
    exact y₀ _ _ r
  exact fun b => ((t v).mp ((cover v h).resolve_left b)).2

end

section
theorem MirrorEnd.under (p : MirrorEnd lib arity u v e p₁ f' l₁ y) (h : Preorder (lookup p₁) e)
    (n : mem z e) (l : ¬mem z u) : Trace (lookup p₁) z v := by
  obtain ⟨b,r,f,t,E,_,frm,c,q⟩ := p
  let P i := ∀ w, E i w → Trace (lookup p₁) w v
  have k : Wide P := by
    intro X Γ i a
    refine allObj s ?_
    intro Y Δ π m w b
    exact (c.low (a.comp (m.ground B)) b).imp (trace_low s h.low b (.const _ v))
  obtain ⟨i,a⟩ := (q.cover z n).resolve_left l
  refine Wide.induct s (P:=P) k ?_ i z a
  intro j ih w m
  by_cases t : RootAt r j
  · exact .edge ((c.parent m).mpr (.inl ⟨t,rfl⟩))
  obtain ⟨k,r⟩ : ∃ k, lookup r j k := Classical.byContradiction fun p =>
    t fun _ q => p ⟨_,q⟩
  have n := (c.ends m).1
  obtain ⟨x,b⟩ := c.all _ (frm.tree.inside _ _ n r)
  exact (Trace.edge ((c.parent m).mpr (.inr ⟨_,r,b⟩))).trans (ih k (frm.tree.back n r) x b)

theorem MirrorEnd.no_skip (p : MirrorEnd lib arity u v e p₁ f' l₁ y)
    (h : Preorder (lookup p₁) e) (n : mem z e) (l : ¬mem z u)
    (b : mem w u) (t : Trace (lookup p₁) z w) : Trace (lookup p₁) v w := by
  obtain ⟨_,_,_,_,E,_,_,c,q⟩ := p
  let P j := ¬mem j u ∨ Trace (lookup p₁) v j
  have k : Wide P := fun j => (Defined.arithmetic s (j.mem (.const _ u))).neg.or
    (trace_low s h.low (.const _ v) j)
  suffices P w from this.resolve_left (fun r => r b)
  refine t.induct s (S:=P) h.inside n k (.inl l) ?_
  rintro x y m r (a|a)
  · obtain ⟨_,t⟩ := (q.cover _ m).resolve_left a
    rcases (c.parent t).mp r with ⟨_,rfl⟩|⟨_,_,g⟩
    · exact .inr (.refl _ _)
    exact .inl (q.lower g)
  exact .inr (a.trans (.edge r))

variable (sp : Spine D d p₀ e p₁) (vis : Preorder (lookup p₀) d)
    (src : Preorder (lookup p₁) e) (tgt : Preorder (lookup p₂) e')
    (old : Tip D p₀ e p₁ i u) (host : D i v) (same : SameBefore u p₁ p₂)
    (end₀ : Le u e')
include sp vis src tgt old host same end₀

theorem Tip.replace_mirror (p : MirrorEnd lib arity u v e' p₂ W₀ l₂ y) : Tip D p₀ e' p₂ i u := by
  have sp' := old.spine sp tgt end₀ same
  refine ⟨end₀,old.prior,?_⟩
  intro z r
  constructor
  · intro a b
    have k := (same.hidden s src old.limit tgt end₀ b).mpr a
    exact ((old.range _ (old.limit.down src.ord b)).mp k) b
  intro a
  refine ⟨⟨_,host,p.under s tgt r a⟩,?_,?_⟩
  · intro j w m t
    exact sp'.down s vis tgt host m (p.no_skip s tgt r a (old.prior _ _ m) t)
  intro j w m _
  have k := old.prior _ _ m
  rcases SetTree.Build.compare _ _ (end₀.ord tgt.ord) (member_ord tgt.ord r) with x|x|x
  · exact (member_ord tgt.ord r).1 _ x _ k
  · exact x ▸ k
  exact (a x).elim

end

section
theorem MirrorEnd.invoice (p : MirrorEnd lib arity u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (n : mem (zero A) b)
    (eq : y = Diagram b p₂ W₀ l₂) : Hides D lib arity p₀ i v e p₁ f' l₁ y := by
  obtain ⟨_,_,_,_,E,rfl,f,k,x⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain ⟨r,rfl⟩ := code_row s k.low k.single f.size (fun _ _ a => (k.ends a).1)
  refine ⟨_,_,_,_,r,rfl,f,n,k,?_⟩
  intro z
  constructor
  · rintro ⟨j,p⟩
    have h := (k.ends p).2
    exact ⟨h,(q.range z h).mpr (x.lower p)⟩
  rintro ⟨h,t⟩
  exact (x.cover z h).resolve_left ((q.range z h).mp t)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MirrorEnd.empty (p : MirrorEnd lib arity u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (eq : y = Diagram (zero A) p₂ W₀ l₂) :
    ∀ w, mem w e → ¬Hidden D p₀ p₁ i w := by
  obtain ⟨_,_,_,_,E,rfl,_,k,x⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  intro w n h
  obtain ⟨_,l⟩ := (x.cover _ n).resolve_left ((q.range _ n).mp h)
  exact SetTree.zero _ _ (k.ends l).1

variable (book : Register.Ledger J K scene b g t a h c)
include book

theorem MirrorEnd.charge (p : MirrorEnd lib arity u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (n : mem k a)
    (r : Bill J scene g h a x m n₀) (j : J x y) (l : mem y scene) :
    ∃ o, Voucher lib arity J D scene g h a p₀ i v e p₁ f' l₁ k o ∧ mem o n₀ := by
  obtain ⟨d,p',f'',l',_,eq,frm,_⟩ := id p
  rcases at_zero frm.tree.ord with z|z
  · subst d
    exact ⟨k,.inl ⟨rfl,p.empty q eq⟩,r.exit book n⟩
  obtain ⟨o,r',k'⟩ := r.step book j l n
  exact ⟨o,.inr ⟨y,p.invoice s q z eq,r'⟩,k'⟩

theorem MirrorEnd.start (p : MirrorEnd lib arity u v e p₁ f' l₁ y)
    (q : Tip D p₀ e p₁ i u) (n : mem k a)
    (j : ¬ Bad J y) (l : mem y scene) :
    ∃ o, Voucher lib arity J D scene g h a p₀ i v e p₁ f' l₁ k o ∧ mem o c := by
  obtain ⟨d,p',f'',l',_,eq,frm,_⟩ := id p
  rcases at_zero frm.tree.ord with z|z
  · subst d
    exact ⟨k,.inl ⟨rfl,p.empty q eq⟩,book.scale.extends n⟩
  obtain ⟨o,r',k'⟩ := Bill.issue book l j n
  exact ⟨o,.inr ⟨y,p.invoice s q z eq,r'⟩,k'⟩

end

section
variable (book : Register.Ledger J K scene b g t a h c) (z₀' : mem (zero A) a)
include book z₀'
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

variable (old : Tip D p₀ e p₁ i u) (host : D i v)
    (tgt : Frame e' p₂ W₀ l₂)
    (same : Replaced u v p₁ f' l₁ p₂ W₀ l₂)
include old host tgt same

omit old tgt same book z₀' in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadow.current (k : Hidden D p₀ p₁ i w) (n : mem w e)
    (m₀ : MarkAt l₁ v m) (n₀' : MarkAt l₀ i n₀) :
    ∃ x, Hides D lib arity p₀ i v e p₁ f' l₁ x ∧ Bill J scene g h a x m n₀ := by
  exact (pr.charge host m₀ n₀').resolve_left (fun p => p.2 _ n k)

omit old tgt same in
theorem Shadow.active (q : Register.Later w e) (k : Hidden D p₀ p₁ i w)
    (below : ∀ z, Trace (lookup p₁) v z → MarkAt l₁ z (zero A)) :
    ∃ n x u, Exposed d p₀ l₀ i n ∧ Bill J scene g h a x (zero A) n ∧
      Tip D p₀ e p₁ i u ∧ MirrorEnd lib arity u v e p₁ f' l₁ x := by
  obtain ⟨n,t⟩ := pr.vis.mark (pr.spine.ends host).1
  have ex := pr.hidden_work s book z₀' host q k t below
  obtain ⟨x,occ,r⟩ := pr.current host k q.1 (below _ (.refl _ _)) t
  obtain ⟨u,tip,e⟩ := occ.tip s pr.spine pr.vis.tree pr.raw.tree q k
  exact ⟨n,x,u,ex,r,tip,e⟩

end

#print axioms Shadow.active

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
