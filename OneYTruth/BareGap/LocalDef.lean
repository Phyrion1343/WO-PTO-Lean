import OneYTruth.BareGap.Certify
import OneYTruth.Gap.OldLogic

/-! # Parameter control for a bare cutoff
This is the bounded formula calculus of Gap.BoundedDef with explicit
control of constants. Only old objects, the head, its height and
the one-point enlargement of the height may occur as parameters.
The varying pool and candidate are free arguments. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open EdgeCode
open BoundedDef (up place place_val)
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d k r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

inductive Safe (H : HeadData V) : U → Prop
  | old {z : U} : V 9 z z → Safe H z
  | carrier : Safe H H.carrier
  | height : Safe H H.height
  | enlarged {b} : RowMatrix.DigitBound H b → Safe H b

theorem Safe.axis (x : Axis H) : Safe H x.val := by
  rcases x.prop with m|m
  · exact .old ((H.ordinals _).mp m).1
  exact m.symm ▸ Safe.height

def Term (H : HeadData V) (Γ : Set (X → U)) (f : X → U) :=
  f ∈ Γ ∨ ∃ u, Safe H u ∧ ∀ x, f x = u

def Def (H : HeadData V) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ p : Formula, Matrix true p ∧ ∃ e : ℕ → X → U, (∀ i, Term H Γ (e i)) ∧
    ∀ x, Sat V p (fun i => e i x) ↔ P x

def Bound (H : HeadData V) (b : U) (c : Y → U) :=
  Safe H b ∧ ∀ v, Mem V v b ↔ ∃ y, c y = v

variable {P Q : X → Prop} {f g u : X → U} {c : Y → U} {b : U}

namespace Term

theorem const (H : HeadData V) {x : U} (w : Safe H x) : Term H Γ (fun _ => x) :=
  .inr ⟨x,w,fun _ => rfl⟩

theorem snd (H : HeadData V) (Γ : Set (X → U)) (c : Y → U) : Term H (up Γ c) (fun z => c z.2) := .inl (.inl rfl)

theorem fst (h : Term H Γ f) (c : Y → U) : Term H (up Γ c) (fun z => f z.1) := by
  rcases h with h|⟨v,s,h⟩
  · exact .inl (.inr ⟨⟨f,h⟩,rfl⟩)
  exact .inr ⟨v,s,fun z => h z.1⟩

theorem split {t : X × Y → U} (h : Term H (up Γ c) t) :
    ∃ f, Term H Γ f ∧ (t = fun z => f z.1) ∨ Term H Γ f ∧ t = fun z => c z.2 := by
  rcases h with (h|⟨a,rfl⟩)|⟨v,s,h⟩
  · exact ⟨_,.inr ⟨const H (.old H.shared),h⟩⟩
  · exact ⟨a.val,.inl ⟨.inl a.property,rfl⟩⟩
  exact ⟨_,.inl ⟨const H s,funext h⟩⟩

theorem comp (h : Term H Γ f) (l : Y → X) (incl : ∀ t ∈ Γ, Term H Δ (t ∘ l)) :
    Term H Δ (f ∘ l) := by
  rcases h with h|⟨u,s,h⟩
  · exact incl _ h
  exact .inr ⟨u,s,fun y => h (l y)⟩

end Term

namespace Def

theorem congr (p : Def H Γ P) (e : ∀ x, P x ↔ Q x) : Def H Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem comp (p : Def H Γ P) (l : Y → X) (incl : ∀ t ∈ Γ, Term H Δ (t ∘ l)) :
    Def H Δ (P ∘ l) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q,m,fun i => e i ∘ l,fun i => (d i).comp l incl,fun y => t _⟩

theorem fst (p : Def H Γ P) (c : Y → U) : Def H (up Γ c) (fun z => P z.1) :=
  p.comp Prod.fst (fun f h => (show Term H Γ f from .inl h).fst c)

theorem neg (p : Def H Γ P) : Def H Γ (fun x => ¬P x) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q.neg,.neg m,e,d,fun x => not_congr (t x)⟩

theorem and (p : Def H Γ P) (q : Def H Γ Q) : Def H Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,m,e,d,t⟩ := p
  obtain ⟨q,n,l,j,v⟩ := q
  obtain ⟨p',m',_,s⟩ := BoundedDef.rename (V := V) m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨q',n',_,u⟩ := BoundedDef.rename (V := V) n (fun i => 2*i+1) (2*width q+2)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  let pair := fun i => if i%2 = 0 then e (i/2) else l (i/2)
  refine ⟨p'.and q',.both m' n',pair,?_,fun x =>
    and_congr ((s _).trans ?_) ((u _).trans ?_)⟩
  · intro i
    unfold pair
    split
    · exact d _
    exact j _
  · convert t x using 1
    apply Iff.of_eq
    congr 1
    funext i
    simp (disch := omega) only [comp_apply,pair,if_pos,show 2*i/2 = i by omega]
  · convert v x using 1
    apply Iff.of_eq
    congr 1
    funext i
    simp (disch := omega) only [comp_apply,pair,if_neg,show (2*i+1)/2 = i by omega]

theorem or (p : Def H Γ P) (q : Def H Γ Q) : Def H Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem imp (p : Def H Γ P) (q : Def H Γ Q) : Def H Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem iff (p : Def H Γ P) (q : Def H Γ Q) : Def H Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem eq (l : Term H Γ f) (r : Term H Γ g) : Def H Γ (fun x => f x = g x) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real]

theorem mem (l : Term H Γ f) (r : Term H Γ g) : Def H Γ (fun x => Mem V (f x) (g x)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real,bel,Mem]

theorem entry (a : Term H Γ f) (l : Term H Γ g) (r : Term H Γ u) :
    Def H Γ (fun x => Graph.Entry V (f x) (g x) (u x)) := by
  refine ⟨Delta.entry 8 9 10,Delta.entry_small (.inr (by decide)),
    fun i => if i = 8 then f else if i = 9 then g else u,?_,fun x => ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  simp [Sat,Delta.entry_real (by unfold Delta.Clean; omega : Delta.Clean 8) (by unfold Delta.Clean; omega : Delta.Clean 9)
    (by unfold Delta.Clean; omega : Delta.Clean 10)]

theorem exIn {S : X × Y → Prop} (p : Def H (up Γ c) S) (t : Term H Γ f)
    (bound : ∀ x v, Mem V v (f x) ↔ ∃ y, c y = v ∧ Mem V v (f x)) :
    Def H Γ (fun x => ∃ y, Mem V (c y) (f x) ∧ S (x,y)) := by
  classical
  obtain ⟨φ,m,e,d,u⟩ := p
  choose g h using fun i => (d i).split
  let use := fun i => e i = fun z => c z.2
  let slot := fun i => if use i then 0 else i+2
  have ok (i) : Term H Γ (g i) := (h i).elim And.left And.left
  obtain ⟨q,n,_,w⟩ := BoundedDef.rename (V := V) m slot (width φ+3) (by
    intro i l
    have := BoundedDef.free_lt l
    unfold slot
    split <;> omega)
  let v := fun i => if i = 1 then f else g (i-2)
  refine ⟨bounded 0 1 q,.bd _ _ (by decide) n,v,?_,?_⟩
  · intro i; unfold v; split
    · exact t
    exact ok _
  intro x
  let σ := fun i => v i x
  have eq (y : Y) : update σ 0 (c y) ∘ slot = fun i => e i (x,y) := by
    funext i
    simp only [comp_apply,slot]
    split
    · next p => exact (update_self _ _ _).trans (congrFun p (x,y)).symm
    next p =>
      rw [update_of_ne (by omega)]
      have a := ((h i).resolve_right fun b => p b.2).2
      simp [σ,v,a]
  have h1 : σ 1 = f x := by simp [σ,v]
  change Sat V (bounded 0 1 q) σ ↔ _
  simp only [Sat,bounded,bel,Real,update_self,update_of_ne (by decide : 1 ≠ 0),h1]
  constructor
  · rintro ⟨b,l,z⟩
    obtain ⟨y,rfl,_⟩ := (bound x b).mp l
    exact ⟨y,l,(u _).mp (eq y ▸ (w _).mp z)⟩
  rintro ⟨y,l,z⟩
  refine ⟨_,l,(w _).mpr ?_⟩
  rw [eq]
  exact (u _).mpr z

theorem ex {S : X × Y → Prop} (p : Def H (up Γ c) S)
    (bound : Bound H b c) : Def H Γ (fun x => ∃ y, S (x,y)) := by
  apply (p.exIn (Term.const H bound.1) (fun _ v => ⟨fun l => by
    obtain ⟨u,e⟩ := (bound.2 v).mp l
    exact ⟨u,e,l⟩,fun ⟨_,_,l⟩ => l⟩)).congr
  exact fun _ => exists_congr fun y => and_iff_right ((bound.2 _).mpr ⟨y,rfl⟩)

theorem all {S : X × Y → Prop} (p : Def H (up Γ c) S)
    (bound : Bound H b c) : Def H Γ (fun x => ∀ y, S (x,y)) :=
  (p.neg.ex bound).neg.congr fun _ => by simp

theorem finite {I : Type} [Fintype I] {p : I → X → Prop} (H : HeadData V) (h : ∀ i, Def H Γ (p i)) :
    Def H Γ (fun x => ∀ i, p i x) := by
  classical
  have pick (s : Finset I) : Def H Γ (fun x => ∀ i ∈ s, p i x) := by
    induction s using Finset.induction_on with
    | empty => exact (eq (Term.const H (.old H.shared)) (Term.const H (.old H.shared))).congr fun _ => by simp
    | @insert i s _ ih => exact ((h i).and ih).congr fun _ => by simp
  simpa only [Finset.mem_univ,forall_const] using pick Finset.univ

theorem any {I : Type} [Fintype I] {p : I → X → Prop} (H : HeadData V) (h : ∀ i, Def H Γ (p i)) :
    Def H Γ (fun x => ∃ i, p i x) :=
  (finite H fun i => (h i).neg).neg.congr fun _ => by simp

end Def


namespace Def
theorem apply {p : Formula} (m : Matrix true p)
    (e : ℕ → X → U) (h : ∀ i, Term H Γ (e i)) :
    Def H Γ (fun x => Sat V p (fun i => e i x)) :=
  ⟨p,m,e,h,fun _ => Iff.rfl⟩

theorem head (H : HeadData V) {p : Formula} (m : Matrix false p)
    (e : ℕ → X → Old V) (h : ∀ i, Term H Γ (fun x => (e i x).val)) :
    Def H Γ (fun x => Sat (part V) p (fun i => e i x)) := by
  let τ := fun i => if i = 13 then (fun _ : X => H.carrier) else
    if i = 0 then fun x => (e 0 x).val else if i = 8 then fun x => (e 1 x).val else
      fun x => (e (i-16) x).val
  refine ⟨_,HeadTest.small p,τ,?_,fun x => HeadTest.correct (H := H) m ?_⟩
  · intro i
    unfold τ
    split_ifs
    · exact Term.const H .carrier
    all_goals exact h _
  constructor
  · simp [τ]
  intro i
  unfold τ HeadTest.slot
  split_ifs <;> simp_all


end Def

theorem numbers (H : HeadData V) : Bound H H.omega (fun x : Num V => x.val) :=
  ⟨.old H.shared,BoundedDef.numbers H⟩

theorem olds (H : HeadData V) : Bound H H.carrier (fun x : Old V => x.val) :=
  ⟨.carrier,BoundedDef.olds H⟩

theorem axes (H : HeadData V) (h : RowMatrix.DigitBound H b) : Bound H b (Axis.val (M := H)) :=
  ⟨.enlarged h,BoundedDef.axes H h⟩

theorem Def.forget (p : Def H Γ P) : BoundedDef.Def V Γ P := by
  obtain ⟨q,m,e,h,t⟩ := p
  refine ⟨_,m,e,?_,t⟩
  intro i
  rcases h i with l|⟨u,_,l⟩
  · exact .inl l
  exact .inr ⟨u,l⟩

#print axioms Def.ex
#print axioms Def.head
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local
