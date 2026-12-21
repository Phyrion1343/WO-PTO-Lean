import OneYTruth.WeakTR.PortShadowTip

/-! Preserving all other histories when the final forest changes. -/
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
variable (sp : Spine D d p₀ e p₁) (vis : Preorder (lookup p₀) d)
    (src : Preorder (lookup p₁) e) (tgt : Preorder (lookup p₂) e')
    (old : Tip D p₀ e p₁ i u) (same : SameBefore u p₁ p₂)
    (end₀ : Le u e')
include sp vis src tgt old same end₀

variable (new₀ : Tip D p₀ e' p₂ i u) (ne : j ≠ i)
include new₀ ne

variable (keep : ∀ z, mem z u → (∀ w, lookup f' z w ↔ lookup W₀ z w) ∧
      (j ≠ i → Hidden D p₀ p₁ j z → ∀ x, lookup l₁ z x → lookup l₂ z x))
include keep

theorem Hides.other (t : Hides D lib arity p₀ j w e p₁ f' l₁ y) :
    Hides D lib arity p₀ j w e' p₂ W₀ l₂ y := by
  obtain ⟨b,r,f,l,h,rfl,t,z,k,g⟩ := t
  have cut {a v} (m : Image h (zero A) a v) : mem v u :=
    old.before s sp vis src ne (k.ends m).2 ((g _).mp ⟨_,m⟩).2
  refine ⟨_,_,_,_,_,rfl,t,z,⟨k.low,k.single,fun m =>
    ⟨(k.ends m).1,end₀.down tgt.ord (cut m)⟩,k.all,fun a b => k.lt a b,?_,?_,k.off,?_⟩,?_⟩
  · intro a v x m
    exact (same _ _ (cut m)).symm.trans (k.parent m)
  · intro a v x m n
    exact (keep v (cut m)).2 ne ((g _).mp ⟨_,m⟩).2 x (k.label m n)
  · intro a v x y m n q
    exact k.word m n (((keep v (cut m)).1 y).mpr q)
  intro v
  exact (g v).trans (old.other s sp vis src tgt same end₀ new₀ ne v)

theorem Voucher.other (t : Voucher lib arity J D scene g h a p₀ j w e p₁ f' l₁ m n₀) :
    Voucher lib arity J D scene g h a p₀ j w e' p₂ W₀ l₂ m n₀ := by
  rcases t with ⟨rfl,k⟩|⟨y,l,q⟩
  · refine .inl ⟨rfl,?_⟩
    intro v n h
    obtain ⟨p,t⟩ := (old.other s sp vis src tgt same end₀ new₀ ne v).mpr ⟨n,h⟩
    exact k _ p t
  exact .inr ⟨y,l.other s sp vis src tgt old same end₀ new₀ ne keep,q⟩

end

section
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
include pr

variable (old : Tip D p₀ e p₁ i u) (host : D i v)
    (tgt : Frame e' p₂ W₀ l₂) (new₀ : Tip D p₀ e' p₂ i u)
    (same : Replaced u v p₁ f' l₁ p₂ W₀ l₂)
include old host tgt new₀ same

theorem Shadow.replace
    (vw : Frame d p₀ f l₃) (ww : Exact (WriteMark l₀ i n₀) d l₃)
    (h₁ : MarkAt l₂ v m)
    (r : Voucher lib arity J D scene g h a p₀ i v e' p₂ W₀ l₂ m n₀) :
    Shadow lib arity J D scene g h a d p₀ f l₃ e' p₂ W₀ l₂ := by
  have sp := old.spine pr.spine tgt.tree new₀.limit same.parent
  refine ⟨vw,tgt,sp,?_,?_,?_,?_⟩
  · intro z l
    by_cases b : mem z u
    · rcases pr.cover z (old.limit.down pr.raw.tree.ord b) with p|⟨j,t⟩
      · exact .inl p
      exact .inr ⟨j,(same.parent.hidden s pr.raw.tree old.limit tgt.tree new₀.limit b).mp t⟩
    exact .inr ⟨_,(new₀.range z l).mpr b⟩
  · intro j z x y t b c
    exact pr.word t b ((same.word _ (old.prior _ _ t) _).mpr c)
  · intro j z k t b
    refine WriteMark.kind ww (sp.ends t).1 (pr.kind t ?_)
    by_cases q : z = v
    · subst z
      exact same.kind _ b
    obtain ⟨_,p⟩ := b
    exact ⟨_,(same.other _ (old.prior _ _ t) q _).mpr p⟩
  intro j z x y t b c
  obtain ⟨_,a₀⟩ := pr.vis.mark (sp.ends t).1
  by_cases q : j = i
  · subst j
    have ze := sp.single t host
    subst z
    obtain rfl := b.unique tgt.data.single h₁
    obtain rfl := c.unique vw.data.single (WriteMark.written ww (sp.ends host).1 a₀)
    exact r
  obtain rfl := c.unique vw.data.single (WriteMark.other ww (sp.ends t).1 q a₀)
  have ne : z ≠ v := by
    rintro rfl
    exact q (sp.inj vw.tree.ord t host)
  obtain ⟨_,b⟩ := b
  have x₀ := pr.charge t ⟨_,(same.other _ (old.prior _ _ t) ne _).mpr b⟩ a₀
  refine x₀.other s pr.spine pr.vis.tree pr.raw.tree tgt.tree old same.parent new₀.limit new₀ q ?_
  intro z p
  refine ⟨same.word _ p,?_⟩
  intro _ t y a
  have nv : z ≠ v := by
    rintro rfl
    exact t.not_visible s pr.spine pr.vis.tree pr.raw.tree host
  exact (same.other _ p nv y).mp a

end

section
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (last₀ : D i v) (end₀ : Register.Later v e)
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
include pr last₀ end₀ pv pw vis raw

omit end₀ vis raw in
theorem Shadow.retain (m : mem z v) (q : Hidden D p₀ p₁ j z) :
    Hidden (Short D i) p₂ p₃ j z := by
  obtain ⟨y,b,t⟩ := q.1
  have m₀ := (pr.spine.ends last₀).2
  have n := (pr.spine.lt b last₀).mpr ((member_ord pr.raw.tree.ord m₀).1 _ m _ (q.after b))
  have up₀ (x w) (r : mem x i) (h : Trace (lookup p₀) x w) :
      Trace (lookup p₂) x w :=
    pv.before.trace s pr.vis.tree (.inl (pr.spine.ends last₀).1) r h
  refine ⟨⟨y,⟨n,b⟩,pw.before.trace s pr.raw.tree (.inl m₀) m t⟩,?_,?_⟩
  · rintro k w ⟨l,p⟩ h
    exact up₀ j k n (q.2.1 _ _ p (h.mono fun _ _ x => (pw.get.mp x).2))
  rintro k w ⟨l,p⟩ h
  exact q.2.2 _ _ p (h.mono fun _ _ x => (pv.get.mp x).2)

omit end₀ in
theorem Shadow.partition (m : mem z v) :
    Hidden (Short D i) p₂ p₃ j z ↔ Hidden D p₀ p₁ j z := by
  refine ⟨?_,pr.retain s last₀ pv pw m⟩
  intro q
  have sp := pr.spine.shorter s last₀ pr.vis.tree pv pw
  rcases pr.cover _ (pr.raw.tree.ord.1 _ (pr.spine.ends last₀).2 _ m) with ⟨k,r⟩|⟨k,r⟩
  · exact (q.not_visible s sp vis.tree raw.tree ⟨(pr.spine.lt r last₀).mpr m,r⟩).elim
  have eq := q.unique s sp vis.tree raw.tree (pr.retain s last₀ pv pw m r)
  exact eq.symm ▸ r

theorem Shadow.retain_all (z : Obj A) :
    (mem z v ∧ Hidden (Short D i) p₂ p₃ j z) ↔ mem z e ∧ Hidden D p₀ p₁ j z := by
  constructor
  · rintro ⟨l,h⟩
    exact ⟨pr.raw.tree.ord.1 _ end₀.1 _ l,(pr.partition s last₀ pv pw vis raw l).mp h⟩
  rintro ⟨l,h⟩
  have n := (end₀.2 _ l).resolve_right (fun t => h.not_visible s pr.spine pr.vis.tree
    pr.raw.tree (t.symm ▸ last₀))
  exact ⟨n,pr.retain s last₀ pv pw n h⟩

omit end₀ vis raw in
theorem Shadow.cut_cover (m : mem z v) :
    (∃ j, Short D i j z) ∨ ∃ j, Hidden (Short D i) p₂ p₃ j z := by
  rcases pr.cover _ (pr.raw.tree.ord.1 _ (pr.spine.ends last₀).2 _ m) with ⟨k,r⟩|⟨k,r⟩
  · exact .inl ⟨_,(pr.spine.lt r last₀).mpr m,r⟩
  exact .inr ⟨k,pr.retain s last₀ pv pw m r⟩

end

section
variable (pr : Shadow lib arity J D scene g h a d p₀ f l₀ e p₁ f' l₁)
    (last₀ : D i v) (end₀ : Register.Later v e)
    (pv : Exact (lookup p₀) i p₂) (pw : Exact (lookup p₁) v p₃)
    (vis : Frame i p₂ W₀ l₂) (raw : Frame v p₃ W₁ l₃)
include pr last₀ end₀ pv pw vis raw

variable (rw₀ : Exact (lookup f') v W₁) (rl₀ : TrimLabels p₁ l₁ v m l₃)
include rw₀ rl₀

theorem Shadow.retain_receipt (q : Voucher lib arity J D scene g h a p₀ j w e p₁ f' l₁ x y) :
    Voucher lib arity J (Short D i) scene g h a p₂ j w v p₃ W₁ l₃ x y := by
  have range := pr.retain_all s (j:=j) last₀ end₀ pv pw vis raw
  rcases q with ⟨rfl,k⟩|⟨b,⟨_,_,_,_,_,rfl,t,n,l,eq⟩,c⟩
  · exact .inl ⟨rfl,fun z m q => by
      obtain ⟨h,r⟩ := (range z).mp ⟨m,q⟩
      exact k z h r⟩
  refine .inr ⟨_,⟨_,_,_,_,_,rfl,t,n,⟨l.low,l.single,?_,l.all,fun a b => l.lt a b,?_,?_,l.off,?_⟩,
    fun z => (eq z).trans (range z).symm⟩,c⟩
  · intro i z r
    exact ⟨(l.ends r).1,((range z).mpr ((eq z).mp ⟨_,r⟩)).1⟩
  · intro i z w r
    have z₀ := ((range z).mpr ((eq z).mp ⟨_,r⟩)).1
    exact (pw.before _ _ z₀).symm.trans (l.parent r)
  · intro i z w r h
    have z₀ := (eq z).mp ⟨_,r⟩
    have ne : ¬lookup p₁ v z := by
      intro p
      obtain ⟨_,_,b⟩ := (pr.spine.parent last₀).mp p
      exact z₀.2.not_visible s pr.spine pr.vis.tree pr.raw.tree b
    exact (rl₀.keep pr.raw ((range z).mpr z₀).1 ne).mpr (l.label r h)
  intro i z w y r h k
  exact l.word r h (rw₀.get.mp k).2

end

#print axioms Shadow.retain_receipt

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
