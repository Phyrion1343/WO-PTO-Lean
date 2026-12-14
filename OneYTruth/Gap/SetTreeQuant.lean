import OneYTruth.Gap.SetTreeNumbers

/-!
# Quantification over the quotient

A bound object is represented by a real coding an internally
well-founded binary relation and by the number naming its root. Only
in the scope of the well-foundedness test do we work with a pointed
graph. Thus the coding never selects a sequence of representatives
for a family of quotient classes.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

def restrict {B : Type} (s : Set (X → B)) (P : X → Prop) : Set ({x // P x} → B) :=
  Set.range fun f : s => f.val ∘ Subtype.val

def Ctx.sub (Γ : Ctx D X) (P : X → Prop) : Ctx D {x // P x} :=
  ⟨restrict Γ.num P,restrict Γ.real P⟩

theorem Term.sub {B : Type} {s : Set (X → B)} {f : X → B} (h : Term s f) (P : X → Prop) :
    Term (restrict s P) (f ∘ Subtype.val) := by
  rcases h with h|⟨b,h⟩
  · exact .inl ⟨⟨f,h⟩,rfl⟩
  exact .inr ⟨b,fun _ => h _⟩

theorem Map.sub (Γ : Ctx D X) (P : X → Prop) : Map (Γ.sub P) Γ Subtype.val :=
  ⟨fun h => h.sub P,fun h => h.sub P⟩

theorem Term.unsub {B : Type} {s : Set (X → B)} {P : X → Prop} {f : {x // P x} → B}
    (h : Term (restrict s P) f) :
    ∃ g, Term s g ∧ ∀ x, f x = g x.val := by
  rcases h with ⟨g,rfl⟩|⟨b,h⟩
  · exact ⟨g.val,.inl g.property,fun _ => rfl⟩
  exact ⟨_,Term.const b,h⟩

theorem Def.guard {P : X → Prop} {Q : {x // P x} → Prop} (d : Def A Γ P)
    (q : Def A (Γ.sub P) Q) :
    Def A Γ (fun x => ∃ h : P x, Q ⟨x,h⟩) := by
  obtain ⟨p,n,r,a,b,t⟩ := q
  choose m l e using fun i => Term.unsub (s := Γ.num) (P := P) (a i)
  choose s k f using fun i => Term.unsub (s := Γ.real) (P := P) (b i)
  have u : Def A Γ (fun x => p.Real W D (fun i => m i x) (fun i => (s i x).val)) :=
    ⟨p,m,s,l,k,fun _ => Iff.rfl⟩
  refine (d.and u).congr fun x => ?_
  have eq (h : P x) :
      p.Real W D (fun i => m i x) (fun i => (s i x).val) ↔ Q ⟨x,h⟩ := by
    exact Iff.trans ((Ren.identity p).transfer (fun i _ => e i ⟨x,h⟩)
      (fun i _ => congrArg Subtype.val (f i ⟨x,h⟩))).symm (t _)
  exact ⟨fun ⟨h,z⟩ => ⟨h,(eq _).mp z⟩,fun ⟨h,z⟩ => ⟨h,(eq _).mpr z⟩⟩

theorem exObj {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ p : Y → Point A, Visible Δ p → Def A Δ (fun y => P (π y) (elem (p y)))) :
    Def A Γ (fun x => ∃ z, P x z) := by
  have f : Def A Γ (fun x => ∃ r : R D, ∃ i : N, ∃ h : Induct D (Edge A r),
      P x (node ⟨r,h⟩ i)) := by
    refine exR ?_
    intro Y Δ π m r l
    refine exN ?_
    intro Z Θ ρ n i k
    let T (z : Z) := Induct D (Edge A (r (ρ z)))
    let q (z : {z // T z}) : Point A := ⟨⟨r (ρ z.val),z.property⟩,i z.val⟩
    have v : Visible (Θ.sub T) q :=
      ⟨(n.real l).sub T,k.sub T⟩
    exact Def.guard (Def.induct A (n.real l))
      (d _ ((m.trans n).trans (Map.sub Θ T)) q v)
  refine f.congr fun x => ⟨fun ⟨_,_,_,p⟩ => ⟨_,p⟩,?_⟩
  rintro ⟨z,p⟩
  obtain ⟨⟨⟨r,h⟩,i⟩,rfl⟩ := points z
  exact ⟨r,i,h,p⟩

theorem allObj {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ p : Y → Point A, Visible Δ p → Def A Δ (fun y => P (π y) (elem (p y)))) :
    Def A Γ (fun x => ∀ z, P x z) :=
  (exObj (P := fun x y => ¬P x y) (fun i m a b => (d i m a b).neg)).neg.congr
    fun x => by simp

/-- A uniformly defined family of quotient classes. -/
structure Expr (Γ : Ctx D X) (f : X → Obj A) : Prop where
  test : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
    ∀ p : Y → Point A, Visible Δ p → Def A Δ (fun y => f (π y) = elem (p y))

variable {f g : X → Obj A} {π : Y → X}

theorem Expr.comp (h : Expr Γ f) (m : Map Δ Γ π) : Expr Δ (f ∘ π) :=
  ⟨fun _ k _ v => h.test _ (m.trans k) _ v⟩

theorem Visible.expr {p : X → Point A} (v : Visible Γ p) : Expr Γ (fun x => elem (p x)) :=
  ⟨fun _ k _ w => Def.point_eq (v.comp k) w⟩

theorem Expr.const (Γ : Ctx D X) (x : Obj A) : Expr Γ (fun _ => x) := by
  obtain ⟨p,rfl⟩ := points x
  exact (Visible.const Γ p).expr

theorem Expr.num (A : Arithmetic W D) (a : Term Γ.num u) :
    Expr Γ (fun x => SetTree.num A (u x)) := (node_def Γ (natGraph A) u a).expr

theorem Expr.eq (a : Expr Γ f) (b : Expr Γ g) : Def A Γ (fun x => f x = g x) := by
  have t : Def A Γ (fun x => ∃ z, f x = z ∧ g x = z) := by
    refine exObj ?_
    intro Y Δ π m p v
    exact (a.test _ m _ v).and (b.test _ m _ v)
  exact t.congr fun _ => by simp [eq_comm]

theorem Expr.mem (a : Expr Γ f) (b : Expr Γ g) :
    Def A Γ (fun x => SetTree.mem (f x) (g x)) := by
  have t : Def A Γ (fun x => ∃ y z, f x = y ∧ g x = z ∧ SetTree.mem y z) := by
    refine exObj ?_
    intro Y Δ π m p v
    refine exObj ?_
    intro Z Θ ρ n q k
    exact (a.test _ (m.trans n) _ (v.comp n)).and
      ((b.test _ (m.trans n) _ k).and (Def.belong (v.comp n) k))
  exact t.congr fun _ => by simp

theorem Expr.by_members
    (h : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → Obj A, Expr Δ z → Def A Δ (fun y => SetTree.mem (z y) (f (π y)))) :
    Expr Γ f := by
  constructor
  intro Y Δ π m p l
  have t : Def A Δ (fun y => ∀ z, SetTree.mem z (f (π y)) ↔ SetTree.mem z (elem (p y))) := by
    refine allObj ?_
    intro Z Θ ρ n q w
    exact (h _ (m.trans n) _ w.expr).iff (Def.belong w (l.comp n))
  exact t.congr fun _ => ⟨ext,fun e _ => by rw [e]⟩

/-- The separation and induction schemes for any fixed predicate
translatable to the original model. -/
def Property (P : Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx D X} {z : X → Obj A}, Expr Γ z → Def A Γ (fun x => P (z x))

theorem Property.separate {P : Obj A → Prop} (h : Property P) (x : Obj A) :
    ∃ y, ∀ z, mem z y ↔ mem z x ∧ P z :=
  SetTree.separate x fun g => h (node_def _ g _ (arg D)).expr

theorem Property.induct {P : Obj A → Prop} (h : Property P)
    (s : ∀ x, (∀ y, mem y x → P y) → P x) : ∀ x, P x :=
  induction (fun g => (h (node_def _ g _ (arg D)).expr).close) s

#print axioms exObj
#print axioms Property.separate

end OmegaY.PTO.Gap.SetTree
