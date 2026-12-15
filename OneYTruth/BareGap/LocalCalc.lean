import OneYTruth.BareGap.LocalDef

/-! Parameter-controlled substitution and quantification over coded fibres. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open EdgeCode
open BoundedDef (up place place_val)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

def Eval (H : HeadData V) (Γ : Set (X → U)) (e : Y → U) (f : X → Y) :=
  Def H (up Γ e) (fun z => f z.1 = z.2)

abbrev Calc (H : HeadData V) (Γ : Set (X → U)) (f : X → Num V) :=
  Eval H Γ (fun n : Num V => n.val) f

abbrev Point (H : HeadData V) (Γ : Set (X → U)) (f : X → Axis H) :=
  Eval H Γ Axis.val f

abbrev nat (i : Num V) := i.val
abbrev old (i : Old V) := i.val

namespace Eval
variable {e : Y → U} {f : X → Y} {b : U} {g : Z → X} {Θ : Set (Z → U)}

theorem of_term (inj : Injective e) (t : Term H Γ (fun x => e (f x))) : Eval H Γ e f :=
  (Def.eq (t.fst e) (Term.snd H Γ e)).congr fun _ => inj.eq_iff

theorem comp (p : Eval H Γ e f) (g : Z → X) (inc : ∀ t ∈ Γ, Term H Θ (t ∘ g)) :
    Eval H Θ e (f ∘ g) := by
  refine Def.comp (Δ := up Θ e) p (fun z : Z × Y => (g z.1,z.2)) ?_
  rintro _ (rfl|⟨t,rfl⟩)
  · exact Term.snd H _ _
  exact (inc _ t.property).fst _

theorem fst (p : Eval H Γ e f) (c : Z → U) : Eval H (up Γ c) e (fun z => f z.1) :=
  p.comp Prod.fst (fun t h => (show Term H Γ t from .inl h).fst c)

theorem bind (p : Eval H Γ e f) (bound : Bound H b e)
    {S : X × Y → Prop} (q : Def H (up Γ e) S) :
    Def H Γ (fun x => S (x,f x)) :=
  ((Def.and p q).ex bound).congr fun _ => by simp

theorem useNum {a : X → Num V} (p : Calc H Γ a)
    {S : X × Num V → Prop} (q : Def H (up Γ nat) S) :
    Def H Γ (fun x => S (x,a x)) :=
  bind p (numbers H) q

theorem useAxis {a : X → Axis H} (p : Point H Γ a)
    {S : X × Axis H → Prop} (q : Def H (up Γ Axis.val) S) :
    Def H Γ (fun x => S (x,a x)) := by
  obtain ⟨_,d⟩ := RowMatrix.digit_bound H
  exact bind p (axes H d) q

theorem number {a : X → Num V} (H : HeadData V) (t : Term H Γ (fun x => (a x).val)) :
    Calc H Γ a := of_term Subtype.val_injective t

theorem axis {a : X → Axis H} (t : Term H Γ (fun x => (a x).val)) :
    Point H Γ a := of_term Axis.injective t

theorem num_lt {a b : X → Num V} (p : Calc H Γ a) (q : Calc H Γ b) :
    letI := numOrder H
    Def H Γ (fun x => a x < b x) := by
  letI := numOrder H
  exact useNum p (useNum (H := H) (q.fst nat)
    (Def.mem ((Term.snd H Γ nat).fst nat) (Term.snd H _ nat)))

theorem axis_lt {a b : X → Axis H} (p : Point H Γ a) (q : Point H Γ b) :
    Def H Γ (fun x => a x < b x) :=
  useAxis p (useAxis (q.fst Axis.val)
    (Def.mem ((Term.snd H Γ Axis.val).fst Axis.val) (Term.snd H _ Axis.val)))

theorem axis_eq {a b : X → Axis H} (p : Point H Γ a) (q : Point H Γ b) :
    Def H Γ (fun x => a x = b x) :=
  useAxis q p

theorem num_eq {a b : X → Num V} (p : Calc H Γ a) (q : Calc H Γ b) :
    Def H Γ (fun x => a x = b x) :=
  useNum q p

theorem binary {op : Num V → Num V → Num V} (d : PairGraph.Defines H op)
    {a b c : X → Num V} (p : Term H Γ (fun x => (a x).val)) (q : Term H Γ (fun x => (b x).val))
    (r : Term H Γ (fun x => (c x).val)) : Def H Γ (fun x => op (a x) (b x) = c x) := by
  let σ := fun i (x : X) => if i = 0 then NatPlus.wObj H else
    if i = 1 then PairGraph.oldNum H (a x) else
    if i = 2 then PairGraph.oldNum H (b x) else PairGraph.oldNum H (c x)
  have ok (i : ℕ) : Term H Γ (fun x => (σ i x).val) := by
    unfold σ
    split_ifs
    · exact Term.const H (.old H.shared)
    all_goals first | exact p | exact q | exact r
  exact (Def.head H (d.small 0 1 2 3) σ ok).congr fun x =>
    d.spec 0 1 2 3 _ (a x) (b x) (c x) rfl rfl rfl rfl

theorem op {op : Num V → Num V → Num V} (d : PairGraph.Defines H op)
    {a b : X → Num V} (p : Calc H Γ a) (q : Calc H Γ b) :
    Calc H Γ (fun x => op (a x) (b x)) := by
  let Θ := up Γ (nat (V := V))
  exact useNum (H := H) (p.fst nat) (useNum (H := H) ((q.fst nat).fst nat)
    (binary d ((Term.snd H Θ nat).fst nat) (Term.snd H _ nat)
      (((Term.snd H Γ nat).fst nat).fst nat)))

theorem constant (H : HeadData V) (a : Num V) : Calc H Γ (fun _ => a) :=
  number H (Term.const H (.old (H.num_old a)))

theorem constAxis (a : Axis H) : Point H Γ (fun _ => a) :=
  axis (Term.const H (.axis a))

theorem cons (d : PairGraph.Defines H A.pair)
    {a : Fin k → X → Num V} {b : X → Num V}
    (p : ∀ i, Calc H Γ (a i)) (q : Calc H Γ b) :
    Calc H Γ (fun x => FiniteBits.cons A k (fun i => a i x) (b x)) := by
  induction k with
  | zero => exact q
  | succ k ih => exact op d (p 0) (ih (a := fun i => a i.succ) (fun i => p i.succ))

end Eval


def Pull (Γ : Set (X → U)) (π : Y → X) : Set (Y → U) :=
  Set.range fun t : Γ => t.val ∘ π

theorem Term.pull {f : X → U} (h : Term H Γ f) (π : Y → X) : Term H (Pull Γ π) (f ∘ π) :=
  h.comp π (fun t e => .inl ⟨⟨t,e⟩,rfl⟩)

theorem Def.image (π : Y → X) (adm : Def H Γ (fun x => ∃ y, π y = x))
    {P : Y → Prop} (p : Def H (Pull Γ π) P) :
    Def H Γ (fun x => ∃ y, π y = x ∧ P y) := by
  obtain ⟨φ,m,e,h,t⟩ := p
  have lift (i : ℕ) : ∃ d, Term H Γ d ∧ e i = d ∘ π := by
    rcases h i with ⟨d,k⟩|⟨u,s,k⟩
    · exact ⟨d.val,.inl d.property,k.symm⟩
    exact ⟨_,Term.const H s,funext k⟩
  choose d obs eq using lift
  have read (y : Y) : EdgeCode.Sat V φ (fun i => d i (π y)) ↔ P y := by
    simpa only [eq,comp_apply] using t y
  apply (adm.and (Def.apply m d obs)).congr
  intro x
  constructor
  · rintro ⟨⟨y,rfl⟩,s⟩; exact ⟨y,rfl,(read _).mp s⟩
  rintro ⟨y,rfl,s⟩; exact ⟨⟨y,rfl⟩,(read _).mpr s⟩

def Map (H : HeadData V) (Δ : Set (Y → U)) (Γ : Set (X → U)) (π : Y → X) :=
  ∀ t ∈ Γ, Term H Δ (t ∘ π)

namespace Map
variable {π : Y → X} {ρ : Z → Y} {Θ : Set (Z → U)}

theorem term (m : Map H Δ Γ π) {t : X → U} (h : Term H Γ t) : Term H Δ (t ∘ π) := h.comp π m
theorem num (m : Map H Δ Γ π) {f : X → Num V} (p : Calc H Γ f) : Calc H Δ (f ∘ π) := p.comp π m
theorem point (m : Map H Δ Γ π) {f : X → Axis H} (p : Point H Γ f) :
    Point H Δ (f ∘ π) := p.comp π m
theorem trans (m : Map H Δ Γ π) (n : Map H Θ Δ ρ) : Map H Θ Γ (π ∘ ρ) :=
  fun _ l => n.term (m _ l)
theorem fst (H : HeadData V) (Γ : Set (X → U)) (e : Y → U) : Map H (up Γ e) Γ Prod.fst :=
  fun t l => (show Term H Γ t from .inl l).fst _
theorem pull (H : HeadData V) (Γ : Set (X → U)) (π : Y → X) : Map H (Pull Γ π) Γ π :=
  fun t l => (show Term H Γ t from .inl l).pull _
theorem refl (H : HeadData V) (Γ : Set (X → U)) : Map H Γ Γ id := fun _ h => .inl h
end Map

namespace Def
variable {b : U}

theorem exFiber {F : X → Type} {e : Y → U}
    (bound : Bound H b e)
    (f : ∀ x, F x → Y) (adm : Def H (up Γ e) (fun z => ∃ y, f z.1 y = z.2))
    {P : ∀ x, F x → Prop}
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ y : ∀ z, F (π z), Term H Θ (fun z => e (f (π z) (y z))) →
      Def H Θ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∃ y, P x y) := by
  let ρ := fun z : Sigma F => (z.1,f z.1 z.2)
  have ok : Def H (up Γ e) (fun z => ∃ y, ρ y = z) := by
    apply adm.congr
    rintro ⟨x,y⟩
    constructor
    · exact fun ⟨i,eq⟩ => ⟨⟨x,i⟩,Prod.ext rfl eq⟩
    rintro ⟨⟨x,i⟩,e⟩
    cases e
    exact ⟨i,rfl⟩
  have m := Map.pull H (up Γ e) ρ
  have a := p Sigma.fst ((Map.fst H Γ e).trans m) Sigma.snd (m.term (Term.snd H _ _))
  apply ((image ρ ok a).ex bound).congr
  intro x
  constructor
  · rintro ⟨y,⟨x,i⟩,eq,h⟩
    cases eq
    exact ⟨i,h⟩
  exact fun ⟨i,h⟩ => ⟨_,⟨x,i⟩,rfl,h⟩

theorem allFiber {F : X → Type} {e : Y → U}
    (bound : Bound H b e)
    (f : ∀ x, F x → Y) (adm : Def H (up Γ e) (fun z => ∃ y, f z.1 y = z.2))
    {P : ∀ x, F x → Prop}
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ y : ∀ z, F (π z), Term H Θ (fun z => e (f (π z) (y z))) →
      Def H Θ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) :=
  (exFiber bound f adm (P := fun x y => ¬P x y) fun π m y l => (p π m y l).neg).neg.congr
    fun _ => by simp

theorem vectors {F : X → Type} {e : Y → U}
    (bound : Bound H b e)
    (f : ∀ x, F x → Y) (adm : Def H (up Γ e) (fun z => ∃ y, f z.1 y = z.2))
    {P : ∀ x, (Fin k → F x) → Prop}
    (p : ∀ {Z : Type} {Θ : Set (Z → U)} (π : Z → X), Map H Θ Γ π →
      ∀ y : ∀ z, Fin k → F (π z), (∀ i, Term H Θ (fun z => e (f (π z) (y z i)))) →
      Def H Θ (fun z => P (π z) (y z))) :
    Def H Γ (fun x => ∀ y, P x y) := by
  induction k generalizing X with
  | zero =>
    apply (p id (Map.refl H Γ) (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).congr
    exact fun x => ⟨fun h y => Subsingleton.elim (Fin.elim0 : Fin 0 → F x) y ▸ h,
      fun h => h _⟩
  | succ k ih =>
    have step : Def H Γ (fun x => ∀ i, ∀ t : Fin k → F x, P x (Fin.cons i t)) := by
      refine allFiber bound f adm ?_
      intro Z Θ π m i l
      have ad : Def H (up Θ e) (fun z => ∃ y, f (π z.1) y = z.2) := by
        refine adm.comp (fun z : Z × Y => (π z.1,z.2)) ?_
        rintro _ (rfl|⟨t,rfl⟩)
        · exact Term.snd H _ _
        exact (m _ t.property).fst _
      refine ih (fun z => f (π z)) ad ?_
      intro W Λ ρ n y d
      refine p (π ∘ ρ) (m.trans n) (fun w => Fin.cons (i (ρ w)) (y w)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact n.term l
      | succ j => simp only [Fin.cons_succ]; exact d j
    refine step.congr fun x => ⟨fun h t => ?_,fun h _ _ => h _⟩
    simpa only [Fin.cons_self_tail] using h (t 0) (Fin.tail t)

end Def
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
