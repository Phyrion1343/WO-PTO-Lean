import OneYTruth.Gap.RowMatrix
import OneYTruth.Gap.ValAbsolute

/-!
# Composition of bounded definitions with parameters

The context lists the observable components of an input. Bounded
formulas may also use parameters from the ambient set structure.
Quantification uses a represented sort or an ordinary set bound.
The index renaming lemma permits repeated arguments and moves every
binder away from the substituted positions.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {P Q : X → Prop} {f g u : X → U} {c : Y → U} {b : U}

def Term (Γ : Set (X → U)) (f : X → U) := f ∈ Γ ∨ ∃ u, ∀ x, f x = u

def up (Γ : Set (X → U)) (code : Y → U) : Set (X × Y → U) :=
  insert (fun z => code z.2) (Set.range fun f : Γ => fun z => f.val z.1)

def Def (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ p : Formula, Matrix true p ∧ ∃ e : ℕ → X → U, (∀ i, Term Γ (e i)) ∧
    ∀ x, Sat V p (fun i => e i x) ↔ P x

theorem free_lt {p : Formula} {i : ℕ} (l : p.free false i) : i < width p := by
  induction p <;> simp only [free,width,Bool.false_eq_true,if_false] at * <;> grind

theorem rename {p : Formula} (m : Matrix true p) (d : ℕ → ℕ) (b : ℕ)
    (bd : ∀ i, p.free false i → d i < b) :
    ∃ q, Matrix true q ∧ (∀ i, q.free false i → ∃ t, p.free false t ∧ i = d t) ∧
      ∀ σ : ℕ → U, Sat V q σ ↔ Sat V p (σ ∘ d) := by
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
  | exists' _ e => cases e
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
    have fixed (x : U) : Sat V p (update σ b x ∘ update d i b) ↔
        Sat V p (update (σ ∘ d) i x) := by
      apply (Ren.identity p).transfer _ (fun _ _ => rfl)
      intro t free
      by_cases n : t = i
      · subst t; simp
      have e := bd t ⟨fun _ => n,.inr free⟩
      simp only [id_eq,comp_apply,update_of_ne n,update_of_ne e.ne]
    simp only [Sat,bounded,bel,Real,update_self,update_of_ne lt.ne,update_of_ne ne.symm,comp_apply]
    exact exists_congr fun x => and_congr Iff.rfl ((a _).trans (fixed x))

namespace Term

theorem const (x : U) : Term Γ (fun _ => x) := .inr ⟨x,fun _ => rfl⟩

theorem snd (Γ : Set (X → U)) (c : Y → U) : Term (up Γ c) (fun z => c z.2) := .inl (.inl rfl)

theorem fst (h : Term Γ f) (c : Y → U) : Term (up Γ c) (fun z => f z.1) := by
  rcases h with h|⟨v,h⟩
  · exact .inl (.inr ⟨⟨f,h⟩,rfl⟩)
  exact .inr ⟨v,fun z => h z.1⟩

theorem split {t : X × Y → U} (h : Term (up Γ c) t) (b : U) :
    ∃ f, Term Γ f ∧ (t = fun z => f z.1) ∨ Term Γ f ∧ t = fun z => c z.2 := by
  rcases h with (h|⟨a,rfl⟩)|⟨v,h⟩
  · exact ⟨_,.inr ⟨const b,h⟩⟩
  · exact ⟨a.val,.inl ⟨.inl a.property,rfl⟩⟩
  exact ⟨_,.inl ⟨const v,funext h⟩⟩

theorem comp (h : Term Γ f) (l : Y → X) (incl : ∀ t ∈ Γ, Term Δ (t ∘ l)) :
    Term Δ (f ∘ l) := by
  rcases h with h|⟨u,h⟩
  · exact incl _ h
  exact .inr ⟨u,fun y => h (l y)⟩

end Term

namespace Def

theorem congr (p : Def V Γ P) (e : ∀ x, P x ↔ Q x) : Def V Γ Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ p

theorem comp (p : Def V Γ P) (l : Y → X) (incl : ∀ t ∈ Γ, Term Δ (t ∘ l)) :
    Def V Δ (P ∘ l) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q,m,fun i => e i ∘ l,fun i => (d i).comp l incl,fun y => t _⟩

theorem fst (p : Def V Γ P) (c : Y → U) : Def V (up Γ c) (fun z => P z.1) :=
  p.comp Prod.fst (fun f h => (show Term Γ f from .inl h).fst c)

theorem neg (p : Def V Γ P) : Def V Γ (fun x => ¬P x) := by
  obtain ⟨q,m,e,d,t⟩ := p
  exact ⟨q.neg,.neg m,e,d,fun x => not_congr (t x)⟩

theorem and (p : Def V Γ P) (q : Def V Γ Q) : Def V Γ (fun x => P x ∧ Q x) := by
  obtain ⟨p,m,e,d,t⟩ := p
  obtain ⟨q,n,l,j,v⟩ := q
  obtain ⟨p',m',_,s⟩ := rename (V := V) m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := free_lt h; omega)
  obtain ⟨q',n',_,u⟩ := rename (V := V) n (fun i => 2*i+1) (2*width q+2)
    (fun i h => by have := free_lt h; omega)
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

theorem or (p : Def V Γ P) (q : Def V Γ Q) : Def V Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto

theorem imp (p : Def V Γ P) (q : Def V Γ Q) : Def V Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto

theorem iff (p : Def V Γ P) (q : Def V Γ Q) : Def V Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => by tauto

theorem eq (l : Term Γ f) (r : Term Γ g) : Def V Γ (fun x => f x = g x) := by
  refine ⟨.eq 0 1,.eq _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real]

theorem mem (l : Term Γ f) (r : Term Γ g) : Def V Γ (fun x => Mem V (f x) (g x)) := by
  refine ⟨bel 0 1,.mem _ _,fun i => if i = 0 then f else g,?_,fun x => ?_⟩
  · intro i; dsimp only; split <;> assumption
  simp [Sat,Real,bel,Mem]

theorem entry (a : Term Γ f) (l : Term Γ g) (r : Term Γ u) :
    Def V Γ (fun x => Graph.Entry V (f x) (g x) (u x)) := by
  refine ⟨Delta.entry 8 9 10,Delta.entry_small (.inr (by decide)),
    fun i => if i = 8 then f else if i = 9 then g else u,?_,fun x => ?_⟩
  · intro i; dsimp only; split_ifs <;> assumption
  simp [Sat,Delta.entry_real (by unfold Delta.Clean; omega : Delta.Clean 8) (by unfold Delta.Clean; omega : Delta.Clean 9)
    (by unfold Delta.Clean; omega : Delta.Clean 10)]

theorem exIn {S : X × Y → Prop} (p : Def V (up Γ c) S) (t : Term Γ f)
    (bound : ∀ x v, Mem V v (f x) ↔ ∃ y, c y = v ∧ Mem V v (f x)) (a : U) :
    Def V Γ (fun x => ∃ y, Mem V (c y) (f x) ∧ S (x,y)) := by
  classical
  obtain ⟨φ,m,e,d,u⟩ := p
  choose g h using fun i => (d i).split a
  let use := fun i => e i = fun z => c z.2
  let slot := fun i => if use i then 0 else i+2
  have ok (i) : Term Γ (g i) := (h i).elim And.left And.left
  obtain ⟨q,n,_,w⟩ := rename (V := V) m slot (width φ+3) (by
    intro i l
    have := free_lt l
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

theorem ex {S : X × Y → Prop} (p : Def V (up Γ c) S)
    (bound : ∀ v, Mem V v b ↔ ∃ y, c y = v) : Def V Γ (fun x => ∃ y, S (x,y)) := by
  apply (p.exIn (Term.const b) (fun _ v => ⟨fun l => by
    obtain ⟨u,e⟩ := (bound v).mp l
    exact ⟨u,e,l⟩,fun ⟨_,_,l⟩ => l⟩) b).congr
  exact fun _ => exists_congr fun y => and_iff_right ((bound _).mpr ⟨y,rfl⟩)

theorem all {S : X × Y → Prop} (p : Def V (up Γ c) S)
    (bound : ∀ v, Mem V v b ↔ ∃ y, c y = v) : Def V Γ (fun x => ∀ y, S (x,y)) :=
  (p.neg.ex bound).neg.congr fun _ => by simp

theorem finite {I : Type} [Fintype I] {p : I → X → Prop} (a : U) (h : ∀ i, Def V Γ (p i)) :
    Def V Γ (fun x => ∀ i, p i x) := by
  classical
  have pick (s : Finset I) : Def V Γ (fun x => ∀ i ∈ s, p i x) := by
    induction s using Finset.induction_on with
    | empty => exact (eq (Term.const a) (Term.const a)).congr fun _ => by simp
    | @insert i s _ ih => exact ((h i).and ih).congr fun _ => by simp
  simpa only [Finset.mem_univ,forall_const] using pick Finset.univ

theorem any {I : Type} [Fintype I] {p : I → X → Prop} (a : U) (h : ∀ i, Def V Γ (p i)) :
    Def V Γ (fun x => ∃ i, p i x) :=
  (finite a fun i => (h i).neg).neg.congr fun _ => by simp

end Def

variable (H : HeadData V)
theorem numbers (u : U) : Mem V u H.omega ↔ ∃ i : Num V, i.val = u :=
  ⟨fun m => ⟨⟨u,(H.numbers _).mpr m⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ (H.numbers _).mp i.property⟩

theorem olds (u : U) : Mem V u H.carrier ↔ ∃ i : Old V, i.val = u :=
  ⟨fun m => ⟨⟨u,(H.old _).mpr m⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ (H.old _).mp i.property⟩

theorem axes {b : U} (d : RowMatrix.DigitBound H b) (u : U) :
    Mem V u b ↔ ∃ i : Canonical.Axis H, i.val = u := by
  rw [d]
  exact ⟨fun m => ⟨⟨u,m⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ i.prop⟩

#print axioms Def.ex
#print axioms Def.and
end OmegaY.PTO.Gap.Thin.BoundedDef
