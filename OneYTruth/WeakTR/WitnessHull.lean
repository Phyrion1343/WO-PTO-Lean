import OneYTruth.WeakTR.Demands

/-! Close the term hull under transitive support enumerations and enclosing levels. Its height is never assumed countable in the constructible class. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

def Covers (x y : Obj A) :=
  HC y ∧ ∃ i a d t, Stage i a d t ∧ mem x a ∧ y = pair i a

omit [Nonempty N] [Nonempty R] in
theorem enclosing (A : Numbers B) :
    Often (fun M : Obj A → Prop => ∀ x, M x → ∃ y, M y ∧ Covers x y) := by
  have p : Supported (A:=A) Covers := by
    refine ⟨?_,fun _ _ _ t => t.1⟩
    intro X Γ x y h k
    apply Defined.arithmetic s (A:=A)
    refine (Relative.hc_property k).and (SetTree.exObj ?_)
    intro Y Δ π m i e
    refine SetTree.exObj ?_
    intro Z Θ ρ n a l
    refine SetTree.exObj ?_
    intro T Λ τ w d u
    refine SetTree.exObj ?_
    intro S Ξ σ v t r
    let α := w.trans v
    let β := n.trans α
    let γ := m.trans β
    exact (stage_def (e.expr.comp β) (l.expr.comp α) (u.expr.comp v) r.expr).and
      (((h.comp γ).mem (l.expr.comp α)).and
        ((k.comp γ).eq ((e.expr.comp β).pair (l.expr.comp α))))
  refine (Often.request p).imp ?_
  intro M m k r x u
  obtain ⟨i,a,d,t,h,o,w⟩ := Relative.hc_iff_stage.mp (k x u)
  have y := o.pair (Relative.stage_hc h o).1
  exact r x u ⟨_,y.inside,y,i,a,d,t,h,w,rfl⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem hull_level (h : Trans b) (k : ∀ x, mem x b → ∃ y, mem y b ∧ Covers x y) : L b := by
  obtain ⟨i,p,q⟩ := ords b h
  have up (x) (u : mem x b) : ∃ j, mem j i ∧ ∃ a d t, Stage j a d t ∧ mem x a ∧ mem a b := by
    obtain ⟨_,v,_,j,a,d,t,w,n,rfl⟩ := k x u
    have m := h _ v _ ((SetTree.mem_double _ _ _).mpr (.inr rfl))
    exact ⟨_,(q _).mpr ⟨h _ m _ ((SetTree.mem_double _ _ _).mpr (.inl rfl)),w.ord⟩,
      _,_,_,w,n,h _ m _ ((SetTree.mem_double _ _ _).mpr (.inr rfl))⟩
  have l : Limit i := by
    rintro ⟨j,n,t⟩
    obtain ⟨m,o⟩ := (q _).mp n
    obtain ⟨r,v,_,_,_,u,w,_⟩ := up j m
    have p := (u.trace _).mpr ⟨w,o⟩
    rcases t _ v with e|rfl
    · exact SetTree.irrefl _ (o.1 _ e _ p)
    exact SetTree.irrefl _ p
  obtain ⟨a,d,t,w⟩ := stage p
  have e : a = b := by
    apply SetTree.ext
    intro z
    rw [w.limit l]
    constructor
    · rintro ⟨j,m,x,y,u,v,n⟩
      obtain ⟨a,o⟩ := (q _).mp m
      obtain ⟨r,_,g,_,_,s,p,k⟩ := up j a
      exact h _ k _ ((s.nested v ((s.trace _).mpr ⟨p,o⟩)).2 _ n)
    intro m
    obtain ⟨j,k,_,_,_,u,v,_⟩ := up _ m
    exact ⟨_,k,_,_,_,u,v⟩
  exact e ▸ w.inside

variable {U : (Obj A → Prop) → Prop}

theorem Often.realize (p : Often U) :
    ∃ b : Obj A, L b ∧ U (fun x => mem x b) ∧ (∀ x, mem x b → HC x) ∧
      Skolem.Seed (fun x => mem x b) := by
  obtain ⟨J,h,q⟩ := (p.and s (transitive s A)).and s (enclosing s A)
  let b := (ordinal_next (omega_ord A)).choose
  have ob := (ordinal_next (omega_ord A)).choose_spec
  have hb : HC b := (Relative.omega_hc A).add (Relative.omega_hc A) (before_mem ob.2 ob.1)
  obtain ⟨w,u,v⟩ := SetTree.closed b
  have e := bound_value s h.1 h.2 w v u (v.trans _ u _ ob.2.1) (fun _ l => hb.down l)
  let M := Coded b J
  have k : ∀ x, M x → HC x := by rintro x ⟨i,a⟩; exact (e _ _ a).2
  have m : Skolem.Seed M :=
    ⟨fun a => (k _ a).inside,fun n => literal (ob.1.1 _ ob.2.1 _ (full A n)),fun a b => a.pair b⟩
  obtain ⟨⟨t,l⟩,j⟩ := q M m k (answers s b h.1)
  obtain ⟨⟨g,z⟩,rfl⟩ := SetTree.points w
  let P (i : N) (x : Obj A) := SetTree.Link g i z ∧ Value b J (node g i) x
  have d : WPredicate P := by
    intro X Γ i x a f
    exact (Defined.arithmetic (Γ:=Γ) s (SetTree.Def.edge A (Term.const g.rel) a (Term.const z))).and
      (eval_def s b h.1 (SetTree.node_def _ g _ a).expr f)
  have f (x) : M x ↔ ∃ i, P i x := by
    constructor
    · rintro ⟨i,a⟩
      obtain ⟨n,u,rfl⟩ := SetTree.mem_elem.mp (e _ _ a).1
      exact ⟨n,u,a⟩
    rintro ⟨_,_,a⟩
    exact ⟨_,a⟩
  let C : Catalogue A := ⟨P,d,fun p q => unique_value s b h.1 _ _ _ p.2 q.2,
    fun {_ x y} a w => (f _).mp (l _ ((f x).mpr ⟨_,a⟩) _ w)⟩
  obtain ⟨a,w⟩ := C.collect s
  have eq : M = fun x => mem x a := funext fun x => propext ((f x).trans (w x).symm)
  rw [eq] at l j t m k
  exact ⟨_,hull_level l j,t,k,m⟩

#print axioms Often.realize
end Inner

end OneY.WeakTR.Source
