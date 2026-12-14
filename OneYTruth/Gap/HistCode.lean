import OneYTruth.Gap.OldLogic

/-! Pure matrices extended by a history query and de Bruijn binders. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode

abbrev Oracle (k : ℕ) (B : Base) := (Fin k → Obj B) → Obj B → Prop

inductive Code (k : ℕ) where
  | basic (p : Formula) (m : Matrix false p) (e : ℕ → ℕ)
  | read (u : Fin k → ℕ) (x : ℕ)
  | neg (p : Code k)
  | both (p q : Code k)
  | ex (p : Code k)

variable {k : ℕ} {B : Base}

def cons {A : Type} (x : A) (σ : ℕ → A) : ℕ → A
  | 0 => x
  | i+1 => σ i

namespace Code
def eval (J : Oracle k B) (σ : ℕ → Obj B) : Code k → Prop
  | .basic p _ e => Sat (part B.V) p (σ ∘ e)
  | .read u x => J (σ ∘ u) (σ x)
  | .neg p => ¬eval J σ p
  | .both p q => eval J σ p ∧ eval J σ q
  | .ex p => ∃ y, eval J (cons y σ) p

def used : Code k → ℕ → Prop
  | .basic p _ e,i => ∃ j, p.free false j ∧ e j = i
  | .read u x,i => (∃ t, u t = i) ∨ x = i
  | .neg p,i => used p i
  | .both p q,i => used p i ∨ used q i
  | .ex p,i => used p (i+1)

def lift (d : ℕ → ℕ) := cons 0 (fun i => d i + 1)
def rename (d : ℕ → ℕ) : Code k → Code k
  | .basic p m e => .basic p m (d ∘ e)
  | .read u x => .read (d ∘ u) (d x)
  | .neg p => .neg (rename d p)
  | .both p q => .both (rename d p) (rename d q)
  | .ex p => .ex (rename (lift d) p)

theorem support (p : Code k) (d : ℕ → ℕ) (i : ℕ) (h : (p.rename d).used i) :
    ∃ j, p.used j ∧ d j = i := by
  induction p generalizing d i with
  | basic p m e =>
    obtain ⟨j,a,rfl⟩ := h
    exact ⟨_,⟨j,a,rfl⟩,rfl⟩
  | read u x =>
    rcases h with ⟨j,rfl⟩|rfl
    · exact ⟨_,.inl ⟨j,rfl⟩,rfl⟩
    exact ⟨_,.inr rfl,rfl⟩
  | neg _ ih => exact ih d i h
  | both _ _ ih jh =>
    rcases h with h|h
    · obtain ⟨j,a,rfl⟩ := ih d i h
      exact ⟨_,.inl a,rfl⟩
    obtain ⟨j,a,rfl⟩ := jh d i h
    exact ⟨_,.inr a,rfl⟩
  | ex p ih =>
    obtain ⟨j,a,e⟩ := ih (lift d) (i+1) h
    cases j with
    | zero => contradiction
    | succ j => exact ⟨j,a,Nat.succ.inj e⟩

theorem transfer (p : Code k) (J : Oracle k B) (d : ℕ → ℕ) (σ τ : ℕ → Obj B)
    (h : ∀ i, p.used i → σ (d i) = τ i) :
    (p.rename d).eval J σ ↔ p.eval J τ := by
  induction p generalizing d σ τ with
  | basic p m e =>
    apply (Ren.identity p).transfer _ (fun _ _ => rfl)
    exact fun i l => h _ ⟨i,l,rfl⟩
  | read u x =>
    have e : σ ∘ d ∘ u = τ ∘ u := funext fun i => h _ (.inl ⟨i,rfl⟩)
    simp only [rename,eval,e,h x (.inr rfl)]
  | neg p ih => exact not_congr (ih d σ τ h)
  | both p q ih jh =>
    exact and_congr (ih d σ τ (fun i l => h i (.inl l))) (jh d σ τ (fun i l => h i (.inr l)))
  | ex p ih =>
    refine exists_congr fun y => ih (lift d) (cons y σ) (cons y τ) ?_
    rintro (_|i) l
    · rfl
    exact h _ l

theorem rename_id (p : Code k) : p.rename id = p := by
  have l : lift id = id := by funext i; cases i <;> rfl
  induction p <;> simp [rename,l, *]

theorem same (p : Code k) (J : Oracle k B) {σ τ : ℕ → Obj B}
    (h : ∀ i, p.used i → σ i = τ i) : p.eval J σ ↔ p.eval J τ := by
  simpa only [rename_id] using transfer p J id σ τ h

end Code

abbrev Property (k : ℕ) (X : Base → Type) := ∀ B, X B → Oracle k B → Prop
def Def {X : Base → Type} (Γ : Ctx X) (P : Property k X) :=
  ∃ p : Code k, ∃ e : ℕ → Var X, (∀ i, p.used i → Term Γ (e i)) ∧
    ∀ B x J, p.eval J (fun i => e i B x) ↔ P B x J

variable {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y}
    {P Q : Property k X} {π : Arr Y X}

namespace Def

theorem pure {R : Pred X} (h : OldDef.Def Γ R) :
    Def (k:=k) Γ (fun B x _ => R B x) := by
  obtain ⟨p,m,e,d,t⟩ := h
  refine ⟨.basic p m id,e,?_,fun B x _ => t B x⟩
  rintro _ ⟨j,l,rfl⟩
  exact d j l

theorem read {u : Fin k → Var X} {f : Var X} (a : ∀ i, Term Γ (u i)) (b : Term Γ f) :
    Def (k:=k) Γ (fun B x J => J (fun i => u i B x) (f B x)) := by
  let e := fun i => if h : i < k then u ⟨i,h⟩ else f
  have l (i : Fin k) : e i.val = u i := dif_pos i.isLt
  have r : e k = f := dif_neg (lt_irrefl _)
  refine ⟨.read Fin.val k,e,?_,fun B x J => ?_⟩
  · intro i _
    unfold e
    split
    · exact a _
    exact b
  simp only [Code.eval,comp_def,l,r]

theorem congr (p : Def Γ P) (e : ∀ B x J, P B x J ↔ Q B x J) : Def Γ Q :=
  (show P = Q from funext fun B => funext fun x => funext fun J => propext (e B x J)) ▸ p

theorem comp (p : Def Γ P) (l : Map Δ Γ π) :
    Def Δ (fun B y J => P B (π B y) J) := by
  obtain ⟨q,e,d,t⟩ := p
  exact ⟨q,fun i B y => e i B (π B y),fun i h => l (d i h),fun _ _ => t _ _⟩

theorem fst (p : Def Γ P) : Def (up Γ) (fun B z J => P B z.1 J) := p.comp (Map.fst Γ)

theorem neg (p : Def Γ P) : Def Γ (fun B x J => ¬P B x J) := by
  obtain ⟨q,e,d,t⟩ := p
  exact ⟨q.neg,e,d,fun B x J => not_congr (t B x J)⟩

theorem and (p : Def Γ P) (q : Def Γ Q) : Def Γ (fun B x J => P B x J ∧ Q B x J) := by
  obtain ⟨p,e,d,t⟩ := p
  obtain ⟨q,l,j,v⟩ := q
  let pair := fun i => if i%2 = 0 then e (i/2) else l (i/2)
  have left (i) : pair (2*i) = e i := by simp [pair]
  have right (i) : pair (2*i+1) = l i := by
    simp (disch := omega) only [pair,if_neg,show (2*i+1)/2 = i by omega]
  refine ⟨.both (p.rename (fun i => 2*i)) (q.rename (fun i => 2*i+1)),pair,?_,fun B x J =>
    and_congr ((p.transfer J _ _ _ ?_).trans (t B x J))
      ((q.transfer J _ _ _ ?_).trans (v B x J))⟩
  · rintro i (h|h)
    · obtain ⟨z,r,rfl⟩ := p.support _ _ h
      rw [left]
      exact d z r
    obtain ⟨z,r,rfl⟩ := q.support _ _ h
    rw [right]
    exact j z r
  · intro i _; simp only [left]
  · intro i _; simp only [right]

end Def
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef.Hist
