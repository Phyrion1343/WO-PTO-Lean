import OneYTruth.BareGap.LocalDef

/-! Pure formulas with parameters from a fixed old model. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.Inside
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
open HeadClock.OldDef (renameOld)
open BoundedDef (Term up)
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {P Q : X → Prop} {f g u : X → U} {c : Y → U} {b : U}

def Def (V : ℕ → U → U → Prop) (Γ : Set (X → U)) (P : X → Prop) :=
  ∃ p : Formula, Matrix false p ∧ ∃ e : ℕ → X → U, (∀ i, Term Γ (e i)) ∧
    ∀ x, Sat V p (fun i => e i x) ↔ P x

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
  obtain ⟨p',m',_,s⟩ := renameOld m (fun i => 2*i) (2*width p+1)
    (fun i h => by have := BoundedDef.free_lt h; omega)
  obtain ⟨q',n',_,u⟩ := renameOld n (fun i => 2*i+1) (2*width q+2)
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

theorem const (a : U) (p : Prop) : Def V Γ (fun _ => p) := by
  have h := eq (V := V) (Γ := Γ) (Term.const a) (Term.const a)
  by_cases e : p
  · exact h.congr fun _ => iff_of_true rfl e
  exact h.neg.congr fun _ => iff_of_false (not_not_intro rfl) e

theorem ordinal (t : Term Γ f) : Def V Γ (fun x => Head.Ord V (f x)) :=
  ⟨_,Index.Pure.ordinal_matrix 0,fun _ => f,fun _ => t,fun _ => Index.ordinal_real 0⟩

theorem ex {S : X × U → Prop} (p : Def V (up Γ id) S) (a : U) :
    Def V Γ (fun x => ∃ y, S (x,y)) := by
  classical
  obtain ⟨φ,m,e,d,u⟩ := p
  choose g h using fun i => (d i).split a
  let slot := fun i => if e i = (fun z => z.2) then 0 else i+1
  have ok (i) : Term Γ (g i) := (h i).elim And.left And.left
  obtain ⟨q,n,_,w⟩ := renameOld m slot (width φ+2) (by
    intro i l
    have := BoundedDef.free_lt l
    unfold slot
    split <;> omega)
  let v := fun i => g (i-1)
  refine ⟨.ex 0 q,.exists' _ rfl n,v,fun _ => ok _,?_⟩
  intro x
  let σ := fun i => v i x
  refine exists_congr fun y => (w _).trans (Iff.trans ?_ (u (x,y)))
  apply Iff.of_eq
  apply congrArg (Sat V φ)
  funext i
  simp only [comp_apply,slot]
  split
  · next p => rw [update_self,p]
  next p =>
    rw [update_of_ne (by omega)]
    have o := ((h i).resolve_right fun b => p b.2).2
    simp [v,o]

theorem unary {p : Formula} (m : Matrix false p) (σ : ℕ → X → U)
    (h : ∀ i, Term {f} (σ i)) (a : U) :
    ∃ q, Matrix false q ∧ ¬q.free false 2 ∧ ∃ env : ℕ → U, env 1 = a ∧
      ∀ x, Sat V q (update env 0 (f x)) ↔ Sat V p (fun i => σ i x) := by
  classical
  have pick (i) : ∃ u, σ i = f ∨ ∀ x, σ i x = u := by
    rcases h i with e|⟨b,t⟩
    · exact ⟨a,.inl e⟩
    exact ⟨b,.inr t⟩
  choose d e using pick
  let w := fun i => if σ i = f then 0 else i+3
  let env := fun i => if i = 1 then a else d (i-3)
  obtain ⟨q,n,l,t⟩ := renameOld m w (width p+4) (by
    intro i v
    have := BoundedDef.free_lt v
    unfold w; split <;> omega)
  refine ⟨q,n,?_,env,by simp [env],fun x => (t _).trans ?_⟩
  · intro b
    obtain ⟨i,_,s⟩ := l _ b
    unfold w at s; split at s <;> omega
  apply Iff.of_eq
  apply congrArg (Sat V p)
  funext i
  simp only [comp_apply,w]
  split
  · next h => simp [h]
  next h =>
    rw [update_of_ne (by omega)]
    simp (disch := omega) only [env,if_neg,Nat.add_sub_cancel]
    exact ((e i).resolve_left h x).symm

theorem separate {P : U → Prop} (p : Def V {id} P) (M : Head.Model V) (a : U) :
    ∃ y, ∀ x, Mem V x y ↔ Mem V x a ∧ P x := by
  obtain ⟨φ,m,σ,h,t⟩ := p
  obtain ⟨q,n,f₀,env,w,e⟩ := unary (V := V) m σ h a
  obtain ⟨y,k⟩ := M.separate q n f₀ env (fun _ _ => False)
  rw [w] at k
  exact ⟨y,fun x => (k _).trans (and_congr Iff.rfl ((e x).trans (t x)))⟩

#print axioms separate
end Def
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.Inside
