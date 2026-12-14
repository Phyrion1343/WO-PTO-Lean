import OneYTruth.Gap.Readback

/-!
# Comprehension in the number and real sorts

The formulas in this module may quantify over every real in the
second-order model. We keep the families of observable parameters
explicit. This permits nonstandard integers and arbitrary Henkin
domains while checking each appeal to full comprehension.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

def Full (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) :=
  ∀ (p : Formula) (x X : ℕ), ¬ p.free true X → Valid W D (comprehension x X p)

structure Arithmetic (W : ℕ → N → N → Prop) (D : (N → Prop) → Prop) where
  model : ModelOf paBase W D
  full : Full W D
  raw : Raw W
  linear : IsStrictTotalOrder N (W lessIndex)
  zero : ∀ x, ¬ W lessIndex x raw.zero
  succ : ∀ i j, ¬ W lessIndex j (raw.S i) ↔ W lessIndex i j
  pred : ∀ i, i = raw.zero ∨ ∃ j, raw.S j = i
  law : PA.PairLaw raw (PA.numbers raw)

theorem arithmetic [Nonempty N] (m : ModelOf paBase W D) (f : Full W D) :
    Nonempty (Arithmetic W D) := by
  obtain ⟨r,l,z,s,p,h⟩ := m.pa
  exact ⟨m,f,r,l,z,s,p,h⟩

abbrev R (D : (N → Prop) → Prop) := {p : N → Prop // D p}

structure Ctx (D : (N → Prop) → Prop) (X : Type) where
  num : Set (X → N)
  real : Set (X → R D)

def Term {B : Type} (Γ : Set (X → B)) (x : X → B) :=
  x ∈ Γ ∨ ∃ b, ∀ i, x i = b

def Def (_A : Arithmetic W D) (Γ : Ctx D X) (P : X → Prop) :=
  ∃ (p : Formula) (n : ℕ → X → N) (r : ℕ → X → R D),
    (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (r i)) ∧
    ∀ x, p.Real W D (fun i => n i x) (fun i => (r i x).val) ↔ P x

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y} {Ω : Ctx D Z}
  {P Q : X → Prop} {π : Y → X} {ρ : Z → Y}

theorem Term.const {B : Type} {t : Set (X → B)} (b : B) :
    Term t (fun _ => b) := .inr ⟨b,fun _ => rfl⟩

structure Map (Δ : Ctx D Y) (Γ : Ctx D X) (π : Y → X) : Prop where
  num : ∀ {n}, Term Γ.num n → Term Δ.num (n ∘ π)
  real : ∀ {r}, Term Γ.real r → Term Δ.real (r ∘ π)

theorem Map.trans (m : Map Δ Γ π) (n : Map Ω Δ ρ) : Map Ω Γ (π ∘ ρ) :=
  ⟨fun h => n.num (m.num h), fun h => n.real (m.real h)⟩

theorem Def.comp (p : Def A Γ P) (m : Map Δ Γ π) : Def A Δ (P ∘ π) := by
  obtain ⟨p,n,r,a,b,t⟩ := p
  exact ⟨p,fun i => n i ∘ π,fun i => r i ∘ π,fun i => m.num (a i),
    fun i => m.real (b i),fun y => t _⟩

theorem Def.congr (p : Def A Γ P) (e : ∀ x, P x ↔ Q x) : Def A Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem Def.neg (p : Def A Γ P) : Def A Γ (fun x => ¬ P x) := by
  obtain ⟨p,n,r,a,b,t⟩ := p
  exact ⟨p.neg,n,r,a,b,fun x => not_congr (t x)⟩

def interlace {B : Type} (n m : ℕ → B) (i : ℕ) :=
  if i % 2 = 0 then n (i/2) else m (i/2)

theorem Term.interlace {B : Type} {t : Set (X → B)} {n m : ℕ → X → B}
    (a : ∀ i, Term t (n i)) (b : ∀ i, Term t (m i)) (i : ℕ) :
    Term t (SetTree.interlace n m i) := by
  unfold SetTree.interlace
  split <;> first | exact a _ | exact b _

@[simp] theorem even {B : Type} (n m : ℕ → B) (i : ℕ) :
    interlace n m (2*i) = n i := by
  simp [interlace,show 2*i/2=i by omega]

@[simp] theorem odd {B : Type} (n m : ℕ → B) (i : ℕ) :
    interlace n m (2*i+1) = m i := by
  simp [interlace,show (2*i+1)/2=i by omega]

theorem Def.and (p : Def A Γ P) (q : Def A Γ Q) :
    Def A Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,n,r,a,b,t⟩ := p
  obtain ⟨q,m,s,c,d,u⟩ := q
  obtain ⟨p',h⟩ := p.ren_exists (2*·) (2*·)
  obtain ⟨q',k⟩ := q.ren_exists (fun i => 2*i+1) (fun i => 2*i+1)
  refine ⟨p'.and q', interlace n m, interlace r s, Term.interlace a c,Term.interlace b d,
    fun x => and_congr (Iff.trans ?_ (t x)) (Iff.trans ?_ (u x))⟩
  · exact (h.transfer (fun i _ => by simp) (fun i _ => by simp)).symm
  exact (k.transfer (fun i _ => by simp) (fun i _ => by simp)).symm

theorem Def.or (p : Def A Γ P) (q : Def A Γ Q) : Def A Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem Def.imp (p : Def A Γ P) (q : Def A Γ Q) : Def A Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem Def.iff (p : Def A Γ P) (q : Def A Γ Q) : Def A Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

variable {u v : X → N} {r : X → R D}

theorem Def.eq (A : Arithmetic W D) (a : Term Γ.num u) (b : Term Γ.num v) :
    Def A Γ (fun x => u x = v x) := by
  obtain ⟨p,h⟩ := A.model.existsSet
  exact ⟨.eq 0 1, interlace (fun _ => u) (fun _ => v), fun _ _ => ⟨p,h⟩,
    Term.interlace (fun _ => a) (fun _ => b),fun _ => Term.const _,fun _ => Iff.rfl⟩

theorem Def.rel (A : Arithmetic W D) (i : ℕ) (a : Term Γ.num u) (b : Term Γ.num v) :
    Def A Γ (fun x => W i (u x) (v x)) := by
  obtain ⟨p,h⟩ := A.model.existsSet
  exact ⟨.rel i 0 1, interlace (fun _ => u) (fun _ => v), fun _ _ => ⟨p,h⟩,
    Term.interlace (fun _ => a) (fun _ => b),fun _ => Term.const _,fun _ => Iff.rfl⟩

theorem Def.mem (A : Arithmetic W D) (a : Term Γ.num u) (b : Term Γ.real r) :
    Def A Γ (fun x => (r x).val (u x)) :=
  ⟨.mem 0 0,fun _ => u,fun _ => r,fun _ => a,fun _ => b,fun _ => Iff.rfl⟩

def along {B C : Type} (Γ : Set (X → B)) (g : C → B) : Set (X × C → B) :=
  insert (fun t => g t.2) (Set.range fun f : Γ => f.val ∘ Prod.fst)

def lift {B C : Type} (Γ : Set (X → B)) : Set (X × C → B) :=
  Set.range fun f : Γ => f.val ∘ Prod.fst

theorem Term.lift {B C : Type} {Γ : Set (X → B)} {f : X → B} (h : Term Γ f) :
    Term (SetTree.lift Γ) (fun t : X × C => f t.1) := by
  rcases h with h|⟨b,h⟩
  · exact .inl ⟨⟨f,h⟩,rfl⟩
  exact .inr ⟨b,fun t => h _⟩

theorem Term.along {B C : Type} {Γ : Set (X → B)} {f : X → B}
    (h : Term Γ f) (g : C → B) : Term (SetTree.along Γ g) (fun t : X × C => f t.1) := by
  rcases h.lift (C := C) with h|h
  · exact .inl (.inr h)
  exact .inr h

theorem Term.pull {B C : Type} {Γ : Set (X → B)} {f : X × C → B}
    (h : Term (SetTree.lift Γ) f) (c : C) :
    Term Γ (fun x => f (x,c)) ∧ ∀ x t, f (x,t) = f (x,c) := by
  rcases h with ⟨g,rfl⟩|⟨b,h⟩
  · exact ⟨.inl g.property,fun _ _ => rfl⟩
  exact ⟨.inr ⟨b,fun _ => h _⟩,fun _ _ => (h _).trans (h _).symm⟩

theorem Term.bind {B : Type} {Γ : Set (X → B)} {f : ℕ → X × B → B}
    (h : ∀ i, Term (SetTree.along Γ id) (f i)) (b : B) :
    ∃ (d : ℕ → ℕ) (n : ℕ → X → B), (∀ i, Term Γ (n i)) ∧
      ∀ i x y, f i (x,y) = (update (fun k => n k x) 0 y) (d i) := by
  classical
  let d i := if f i = Prod.snd then 0 else i+1
  let n i x := f (i-1) (x,b)
  refine ⟨d,n,?_,?_⟩
  · intro i
    rcases h (i-1) with (e|e)|e
    · exact .inr ⟨b,fun x => congrFun e (x,b)⟩
    exact ((show Term (SetTree.lift Γ) _ from .inl e).pull b).1
    exact ((show Term (SetTree.lift Γ) _ from .inr e).pull b).1
  intro i x y
  unfold d
  split
  · rename_i e
    simp [e]
  rename_i ne
  rw [update_of_ne (Nat.succ_ne_zero _)]
  change _ = f (i+1-1) (x,b)
  rw [Nat.add_sub_cancel]
  have p : Term (SetTree.lift Γ) (f i) := by
    rcases h i with (e|e)|e
    · exact (ne e).elim
    · exact .inl e
    exact .inr e
  exact (p.pull b).2 x y

def Ctx.n (Γ : Ctx D X) : Ctx D (X × N) := ⟨along Γ.num id,lift Γ.real⟩
def Ctx.upR (Γ : Ctx D X) : Ctx D (X × R D) := ⟨lift Γ.num,along Γ.real id⟩

theorem Map.n (Γ : Ctx D X) : Map Γ.n Γ Prod.fst :=
  ⟨fun h => h.along id, fun h => h.lift⟩

theorem Map.upR (Γ : Ctx D X) : Map Γ.upR Γ Prod.fst :=
  ⟨fun h => h.lift, fun h => h.along id⟩

theorem Def.exN {P : X → N → Prop} (p : Def A Γ.n (fun x => P x.1 x.2)) :
    Def A Γ (fun x => ∃ y, P x y) := by
  obtain ⟨p,n,r,a,b,t⟩ := p
  obtain ⟨d,l,h,e⟩ := Term.bind a A.raw.zero
  obtain ⟨q,v⟩ := p.ren_exists d id
  refine ⟨q.ex 0,l,fun i x => r i (x,A.raw.zero),h,
    fun i => ((b i).pull A.raw.zero).1,fun x => exists_congr fun y => ?_⟩
  exact Iff.trans (v.transfer (fun i _ => e i x y)
    (fun i _ => congrArg Subtype.val (((b i).pull A.raw.zero).2 x y))).symm (t (x,y))

theorem Def.exR {P : X → R D → Prop} (p : Def A Γ.upR (fun x => P x.1 x.2)) :
    Def A Γ (fun x => ∃ y, P x y) := by
  obtain ⟨p,n,r,a,b,t⟩ := p
  obtain ⟨m,z⟩ := A.model.existsSet
  let c : R D := ⟨m,z⟩
  obtain ⟨d,l,h,e⟩ := Term.bind b c
  obtain ⟨q,v⟩ := p.ren_exists id d
  refine ⟨q.exSet 0,fun i x => n i (x,c),l,fun i => ((a i).pull c).1,h,fun x => ?_⟩
  have eq (y : R D) :
      q.Real W D (fun i => n i (x,c)) (update (fun i => (l i x).val) 0 y.val) ↔ P x y := by
    refine Iff.trans (v.transfer (fun i _ => ((a i).pull c).2 x y) ?_).symm (t (x,y))
    intro i _
    rw [e i x y]
    by_cases v : d i = 0
    · simp [v]
    simp only [update_of_ne v]
  exact ⟨fun ⟨u,a,h⟩ => ⟨⟨u,a⟩,(eq _).mp h⟩,
    fun ⟨u,a⟩ => ⟨u.val,u.property,(eq u).mpr a⟩⟩

theorem exN {P : X → N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ u : Y → N, Term Δ.num u → Def A Δ (fun y => P (π y) (u y))) :
    Def A Γ (fun x => ∃ u, P x u) :=
  Def.exN (p _ (Map.n Γ) Prod.snd (.inl (.inl rfl)))

theorem exR {P : X → R D → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ r : Y → R D, Term Δ.real r → Def A Δ (fun y => P (π y) (r y))) :
    Def A Γ (fun x => ∃ u, P x u) :=
  Def.exR (p _ (Map.upR Γ) Prod.snd (.inl (.inl rfl)))

theorem allN {P : X → N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ u : Y → N, Term Δ.num u → Def A Δ (fun y => P (π y) (u y))) :
    Def A Γ (fun x => ∀ u, P x u) :=
  (exN (P := fun x y => ¬P x y) (fun i m a b => (p i m a b).neg)).neg.congr
    fun x => by simp

theorem allR {P : X → R D → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ r : Y → R D, Term Δ.real r → Def A Δ (fun y => P (π y) (r y))) :
    Def A Γ (fun x => ∀ u, P x u) :=
  (exR (P := fun x y => ¬P x y) (fun i m a b => (p i m a b).neg)).neg.congr
    fun x => by simp

def single (D : (N → Prop) → Prop) : Ctx D N := ⟨{id},∅⟩

theorem arg (D : (N → Prop) → Prop) : Term (single D).num id := .inl rfl

theorem Def.close {P : N → Prop} (p : Def A (single D) P) : D P := by
  classical
  obtain ⟨p,n,r,h,l,t⟩ := p
  let d (i : ℕ) := if n i = id then 0 else i+1
  obtain ⟨q,k⟩ := p.ren_exists d id
  let σ (i : ℕ) := n (i-1) A.raw.zero
  let η (i : ℕ) := (r i A.raw.zero).val
  have eq (x : N) : q.Real W D (update σ 0 x) η ↔ P x := by
    refine Iff.trans (k.transfer ?_ ?_).symm (t x)
    · intro i _
      unfold d
      split
      · rename_i e
        simp [e]
      rename_i e
      rw [update_of_ne (Nat.succ_ne_zero _)]
      rcases h i with z|⟨b,f⟩
      · exact (e z).elim
      exact (f _).trans (f _).symm
    intro i _
    rcases l i with z|⟨b,f⟩
    · exact (show False from z).elim
    exact congrArg Subtype.val ((f _).trans (f _).symm)
  have fresh : ¬q.free true q.bound := fun h => (lt_irrefl _) (free_lt h)
  obtain ⟨Y,b,e⟩ := A.full q 0 q.bound fresh σ η (fun i => (r i _).property)
  rw [real_all] at e
  have t : Y = P := by
    funext x
    have v := e x
    simp only [real_imp,Real,update_self,real_updateSet fresh] at v
    exact propext ((Iff.intro v.1 v.2).trans (eq x))
  exact t ▸ b

theorem Def.falsehood (A : Arithmetic W D) (Γ : Ctx D X) :
    Def A Γ (fun _ => False) :=
  (Def.eq A (Γ := Γ) (Term.const A.raw.zero) (Term.const A.raw.zero)).neg.congr
    fun _ => by simp

theorem Def.top (A : Arithmetic W D) (Γ : Ctx D X) : Def A Γ (fun _ => True) :=
  (Def.falsehood A Γ).neg.congr fun _ => by simp

#print axioms Def.close

end OmegaY.PTO.Gap.SetTree
