import OneYTruth.Gap.SetTreeSeparation

/-!
# Relative definability over the constructible class

All parameters are required to belong to the class. The semantic
combinators construct actual finite pure membership formulas.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


structure Term (Γ : Set (X → Obj A)) (f : X → Obj A) : Prop where
  inside : ∀ x, L (f x)
  term : f ∈ Γ ∨ ∃ u, L u ∧ ∀ x, f x = u

def up (Γ : Set (X → Obj A)) : Set (X × Subtype (@L _ W D A) → Obj A) :=
  insert (fun z => z.2.val) (Set.range fun f : Γ => fun z => f.val z.1)

def Def (Γ : Set (X → Obj A)) (P : X → Prop) :=
  ∃ p : Formula, Matrix false p ∧ ∃ e : ℕ → X → Obj A, (∀ i, Term Γ (e i)) ∧
    ∀ x, On L (fun i => e i x) p ↔ P x

theorem rename {p : Formula} (m : Matrix false p) (d : ℕ → ℕ) (b : ℕ)
    (bd : ∀ i, p.free false i → d i < b) :
    ∃ q, Matrix false q ∧ (∀ i, q.free false i → ∃ t, p.free false t ∧ i = d t) ∧
      ∀ σ : ℕ → Obj A, On L σ q ↔ On L (σ ∘ d) p := by
  induction m generalizing d b with
  | eq i j =>
    refine ⟨.eq (d i) (d j),.eq _ _,?_,fun _ => Iff.rfl⟩
    rintro _ ⟨_,rfl|rfl⟩
    · exact ⟨i,⟨rfl,.inl rfl⟩,rfl⟩
    exact ⟨j,⟨rfl,.inr rfl⟩,rfl⟩
  | mem i j =>
    refine ⟨bel (d i) (d j),.mem _ _,?_,fun _ => Iff.rfl⟩
    rintro _ ⟨_,rfl|rfl⟩
    · exact ⟨i,⟨rfl,.inl rfl⟩,rfl⟩
    exact ⟨j,⟨rfl,.inr rfl⟩,rfl⟩
  | neg _ ih =>
    obtain ⟨q,h,l,a⟩ := ih d b bd
    exact ⟨q.neg,.neg h,l,fun σ => not_congr (a σ)⟩
  | both _ _ ih jh =>
    obtain ⟨q,h,l,a⟩ := ih d b (fun i v => bd i (.inl v))
    obtain ⟨r,k,t,w⟩ := jh d b (fun i v => bd i (.inr v))
    refine ⟨q.and r,.both h k,?_,fun σ => and_congr (a σ) (w σ)⟩
    rintro i (c|c)
    · obtain ⟨z,f,s⟩ := l _ c
      exact ⟨z,.inl f,s⟩
    obtain ⟨z,f,s⟩ := t _ c
    exact ⟨z,.inr f,s⟩
  | @exists' p i _ _ ih =>
    have ok (t : ℕ) (f : p.free false t) : update d i b t < b+1 := by
      by_cases e : t = i
      · subst t; simp
      rw [update_of_ne e]
      exact (bd t ⟨fun _ => e,f⟩).trans (Nat.lt_succ_self _)
    obtain ⟨q,h,l,a⟩ := ih (update d i b) (b+1) ok
    refine ⟨.ex b q,.exists' _ rfl h,?_,fun σ => ?_⟩
    · rintro t ⟨n,m⟩
      obtain ⟨v,e,o⟩ := l _ m
      have f : v ≠ i := by rintro rfl; simp [n rfl] at o
      exact ⟨v,⟨fun _ => f,e⟩,o.trans (update_of_ne f _ _)⟩
    refine exists_congr fun x => and_congr Iff.rfl ((a _).trans (on_congr ‹Matrix false p› ?_))
    intro t free
    by_cases n : t = i
    · subst t; simp
    have e := bd t ⟨fun _ => n,free⟩
    simp only [comp_apply,update_of_ne n,update_of_ne e.ne]
  | @bd p i j ne _ ih =>
    have lt := bd j ⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩
    have ok (t : ℕ) (f : p.free false t) : update d i b t < b+1 := by
      by_cases e : t = i
      · subst t; simp
      rw [update_of_ne e]
      exact (bd t ⟨fun _ => e,.inr f⟩).trans (Nat.lt_succ_self _)
    obtain ⟨q,h,l,a⟩ := ih (update d i b) (b+1) ok
    refine ⟨bounded b (d j) q,.bd _ _ lt.ne' h,?_,fun σ => ?_⟩
    · rintro t ⟨n,m|m⟩
      · exact ⟨j,⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩,m.2.resolve_left (n rfl)⟩
      obtain ⟨v,e,o⟩ := l _ m
      have f : v ≠ i := by rintro rfl; simp [n rfl] at o
      exact ⟨v,⟨fun _ => f,.inr e⟩,o.trans (update_of_ne f _ _)⟩
    have fixed (x : Obj A) : On L (update σ b x ∘ update d i b) p ↔
        On L (update (σ ∘ d) i x) p := by
      apply on_congr ‹Matrix false p›
      intro t free
      by_cases n : t = i
      · subst t; simp
      have e := bd t ⟨fun _ => n,.inr free⟩
      simp only [comp_apply,update_of_ne n,update_of_ne e.ne]
    simp only [On,bounded,bel,update_self,update_of_ne lt.ne,update_of_ne ne.symm,comp_apply]
    exact exists_congr fun x => and_congr Iff.rfl (and_congr Iff.rfl ((a _).trans (fixed x)))


theorem Term.const (h : L a) : Term Γ (fun _ => a) :=
  ⟨fun _ => h,.inr ⟨a,h,fun _ => rfl⟩⟩

theorem Term.snd (Γ : Set (X → Obj A)) : Term (up Γ) (fun z => z.2.val) :=
  ⟨fun z => z.2.property,.inl (.inl rfl)⟩

theorem Term.fst (h : Term Γ f) : Term (up Γ) (fun z => f z.1) := by
  refine ⟨fun z => h.inside _,?_⟩
  rcases h.term with h|⟨v,l,h⟩
  · exact .inl (.inr ⟨⟨f,h⟩,rfl⟩)
  exact .inr ⟨v,l,fun z => h z.1⟩

theorem Term.split {t : X × Subtype (@L _ W D A) → Obj A} (h : Term (up Γ) t) :
    ∃ f, Term Γ f ∧ ((t = fun z => f z.1) ∨ t = fun z => z.2.val) := by
  obtain ⟨l,(h|⟨a,rfl⟩)|⟨v,q,h⟩⟩ := h
  · exact ⟨_,const (omega_L _),.inr h⟩
  · exact ⟨a.val,⟨fun x => l (x,⟨_,omega_L _⟩),.inl a.property⟩,.inl rfl⟩
  exact ⟨_,const q,.inl (funext h)⟩

def Map (Δ : Set (Y → Obj A)) (Γ : Set (X → Obj A)) (π : Y → X) :=
  ∀ ⦃f : X → Obj A⦄, Term Γ f → Term Δ (f ∘ π)

theorem Term.comp (h : Term Γ f) (m : Map Δ Γ π) : Term Δ (f ∘ π) := m h

theorem Map.trans (m : Map Δ Γ π) (n : Map Θ Δ ρ) : Map Θ Γ (π ∘ ρ) :=
  fun {_} h => n (m h)

theorem Map.fst (Γ : Set (X → Obj A)) : Map (up Γ) Γ Prod.fst := fun {_} h => h.fst

namespace Def

theorem congr (p : Def Γ P) (e : ∀ x, P x ↔ Q x) : Def Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem comp (p : Def Γ P) (m : Map Δ Γ π) : Def Δ (P ∘ π) := by
  obtain ⟨q,h,e,d,t⟩ := p
  exact ⟨q,h,fun i => e i ∘ π,fun i => (d i).comp m,fun y => t _⟩

theorem neg (p : Def Γ P) : Def Γ (fun x => ¬P x) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q.neg,.neg m,e,d,fun x => not_congr (t x)⟩

theorem and (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,m,e,d,t⟩ := p
  obtain ⟨q,n,l,j,v⟩ := q
  obtain ⟨p',m',_,s⟩ := rename (A := A) m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨q',n',_,u⟩ := rename (A := A) n (fun i => 2*i+1) (2*width q+2)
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

theorem or (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem imp (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem iff (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem eq (l : Term Γ f) (r : Term Γ g) : Def Γ (fun x => f x = g x) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [On]

theorem mem (l : Term Γ f) (r : Term Γ g) : Def Γ (fun x => SetTree.mem (f x) (g x)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [On,bel]

theorem ex {S : X × Subtype (@L _ W D A) → Prop} (p : Def (up Γ) S) :
    Def Γ (fun x => ∃ y, S (x,y)) := by
  classical
  obtain ⟨φ,m,e,d,u⟩ := p
  choose g h using fun i => (d i).split
  let use := fun i => e i = fun z => z.2.val
  let slot := fun i => if use i then 0 else i+1
  obtain ⟨q,n,_,w⟩ := rename (A := A) m slot (width φ+2) (by
    intro i l
    have := BoundedDef.free_lt l
    unfold slot
    split <;> omega)
  let v := fun i => g (i-1)
  refine ⟨.ex 0 q,.exists' _ rfl n,v,fun i => (h _).1,?_⟩
  intro x
  let σ := fun i => v i x
  have eq (y : Subtype (@L _ W D A)) : update σ 0 y.val ∘ slot = fun i => e i (x,y) := by
    funext i
    simp only [comp_apply,slot]
    split
    · next p => exact (update_self _ _ _).trans (congrFun p (x,y)).symm
    next p =>
      rw [update_of_ne (by omega)]
      have a := (h i).2.resolve_right p
      simp [σ,v,a]
  change (∃ y, L y ∧ On L (update σ 0 y) q) ↔ _
  constructor
  · rintro ⟨b,l,z⟩
    exact ⟨⟨b,l⟩,(u _).mp (eq ⟨b,l⟩ ▸ (w _).mp z)⟩
  rintro ⟨y,z⟩
  refine ⟨_,y.property,(w _).mpr ?_⟩
  rw [eq]
  exact (u _).mpr z

theorem pull {Θ : Ctx D X} (p : Def Γ P) (e : ∀ f ∈ Γ, Expr Θ f) : SetTree.Def A Θ P := by
  obtain ⟨φ,m,s,d,h⟩ := p
  refine (on_def (σ := fun x i => s i x) class_def m ?_).congr h
  intro i
  rcases (d i).term with t|⟨v,_,t⟩
  · exact e _ t
  rw [funext t]
  exact Expr.const _ _

end Def

theorem exL {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ f : Y → Obj A, Term Δ f → Def Δ (fun y => P (π y) (f y))) :
    Def Γ (fun x => ∃ y, L y ∧ P x y) := by
  refine (d Prod.fst (Map.fst Γ) _ (Term.snd Γ)).ex.congr fun x => ?_
  exact ⟨fun ⟨z,h⟩ => ⟨_,z.property,h⟩,fun ⟨v,l,h⟩ => ⟨⟨v,l⟩,h⟩⟩

theorem allL {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ f : Y → Obj A, Term Δ f → Def Δ (fun y => P (π y) (f y))) :
    Def Γ (fun x => ∀ y, L y → P x y) :=
  (exL (P := fun x y => ¬P x y) (fun π m f t => (d π m f t).neg)).neg.congr fun _ => by simp

theorem exMem {P : X → Obj A → Prop} (h : Term Γ f)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Obj A, Term Δ y → Def Δ (fun z => P (π z) (y z))) :
    Def Γ (fun x => ∃ y, mem y (f x) ∧ P x y) := by
  refine (exL (P := fun x y => mem y (f x) ∧ P x y)
    (fun π m y t => (Def.mem t (h.comp m)).and (d π m y t))).congr fun x => ?_
  exact exists_congr fun y => and_iff_right_of_imp fun e => (h.inside _).down e.1

theorem allMem {P : X → Obj A → Prop} (h : Term Γ f)
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ y : Y → Obj A, Term Δ y → Def Δ (fun z => P (π z) (y z))) :
    Def Γ (fun x => ∀ y, mem y (f x) → P x y) :=
  (exMem (P := fun x y => ¬P x y) h (fun π m y t => (d π m y t).neg)).neg.congr fun _ => by simp

def Unary (P : Obj A → Prop) := ∀ {X : Type} {Γ : Set (X → Obj A)} {f : X → Obj A},
  Term Γ f → Def Γ (fun x => P (f x))

def Binary (P : Obj A → Obj A → Prop) := ∀ {X : Type} {Γ : Set (X → Obj A)} {f g : X → Obj A},
  Term Γ f → Term Γ g → Def Γ (fun x => P (f x) (g x))

theorem Unary.separate {P : Obj A → Prop} (d : Unary P) (h : L a) :
    ∃ y, L y ∧ ∀ z, mem z y ↔ mem z a ∧ P z := by
  classical
  let T := {z : Obj A // L z}
  let Γ : Set (T → Obj A) := {Subtype.val}
  have l : Term Γ Subtype.val := ⟨fun z => z.property,.inl rfl⟩
  obtain ⟨φ,m,e,s,k⟩ := d l
  let use := fun i => e i = Subtype.val
  let slot := fun i => if use i then 0 else i+2
  obtain ⟨q,n,_,w⟩ := rename (A := A) m slot (width φ+3) (by
    intro i l
    have := BoundedDef.free_lt l
    unfold slot
    split <;> omega)
  let σ := fun i => if i = 1 then a else e (i-2) ⟨a,h⟩
  have ok (i) : L (σ i) := by unfold σ; split; exact h; exact (s _).inside _
  obtain ⟨b,r,v⟩ := separate_L n σ ok
  refine ⟨b,r,fun z => (v z).trans ?_⟩
  have h1 : σ 1 = a := by simp [σ]
  rw [h1,w]
  apply and_congr_right
  intro g
  let y : T := ⟨z,h.down g⟩
  have eq : update σ 0 z ∘ slot = fun i => e i y := by
    funext i
    simp only [comp_apply,slot]
    split
    · next p => exact (update_self _ _ _).trans (congrFun p y).symm
    next p =>
      rw [update_of_ne (by omega)]
      obtain ⟨u,_,t⟩ := (s i).term.resolve_left p
      simp [σ,t]
  rw [eq]
  exact k y

#print axioms Unary.separate
#print axioms allL


end Relative

end Build

end OmegaY.PTO.Gap.SetTree
