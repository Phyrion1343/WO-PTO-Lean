import OneYTruth.Gap.BoundedDef

/-!
# Separating predicates of coded elements

Parameters are placed above slots 0, 1, 2. A bounded formula of the
head may be used in a bounded ambient definition after relativizing
all its quantifiers to the head carrier.
-/
namespace OmegaY.PTO.Gap.Thin.BoundedDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
variable {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {P Q : X → Prop} {f g u : X → U} {c : Y → U} {b : U} {H : HeadData V}

namespace Def

theorem apply {p : Formula} (m : Matrix true p)
    (e : ℕ → X → U) (h : ∀ i, Term Γ (e i)) :
    Def V Γ (fun x => Sat V p (fun i => e i x)) :=
  ⟨p,m,e,h,fun _ => Iff.rfl⟩

theorem head (H : HeadData V) {p : Formula} (m : Matrix false p)
    (e : ℕ → X → Old V) (h : ∀ i, Term Γ (fun x => (e i x).val)) :
    Def V Γ (fun x => Sat (part V) p (fun i => e i x)) := by
  let τ := fun i => if i = 13 then (fun _ : X => H.carrier) else
    if i = 0 then fun x => (e 0 x).val else if i = 8 then fun x => (e 1 x).val else
      fun x => (e (i-16) x).val
  refine ⟨_,HeadTest.small p,τ,?_,fun x => HeadTest.correct (H := H) m ?_⟩
  · intro i
    unfold τ
    split_ifs
    · exact Term.const _
    all_goals exact h _
  constructor
  · simp [τ]
  intro i
  unfold τ HeadTest.slot
  split_ifs <;> simp_all

theorem unary {p : Formula} (m : Matrix true p) (σ : ℕ → X → U)
    (h : ∀ i, Term {f} (σ i)) (a : U) :
    ∃ q, Matrix true q ∧ ¬q.free false 2 ∧ ∃ env : ℕ → U, env 1 = a ∧
      ∀ x, Sat V q (update env 0 (f x)) ↔ Sat V p (fun i => σ i x) := by
  classical
  have pick (i) : ∃ u, σ i = f ∨ ∀ x, σ i x = u := by
    rcases h i with e|⟨b,t⟩
    · exact ⟨a,.inl e⟩
    exact ⟨b,.inr t⟩
  choose d e using pick
  let w := fun i => if σ i = f then 0 else i+3
  let env := fun i => if i = 1 then a else d (i-3)
  obtain ⟨q,n,l,t⟩ := rename (V := V) m w (width p+4) (by
    intro i v
    have := free_lt v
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

theorem separate (p : Def V {f} P) (H : HeadData V) (a : U)
    (bd : ∀ x, Mem V (f x) a) :
    ∃ y, (∀ t, Mem V t y → Mem V t a) ∧ ∀ x, Mem V (f x) y ↔ P x := by
  obtain ⟨φ,m,σ,h,t⟩ := p
  obtain ⟨q,n,f₀,env,w,e⟩ := unary (V := V) m σ h a
  obtain ⟨y,k⟩ := Canonical.separate H q n f₀ env
  rw [w] at k
  exact ⟨y,fun z l => ((k z).mp l).1,fun x =>
    (k _).trans ((and_iff_right (bd x)).trans ((e x).trans (t x)))⟩

theorem reals {P : Num V → Prop} (p : Def V {fun x : Num V => x.val} P)
    (H : HeadData V) : Reals V P := by
  obtain ⟨u,t,s⟩ := p.separate H H.omega fun x => (H.numbers _).mp x.property
  exact ⟨u,fun x l => (H.numbers _).mpr (t x l),funext fun i => propext (s i)⟩

theorem old (p : Def V (up Γ (fun x : Old V => x.val)) (fun z => P z.1)) (H : HeadData V) :
    Def V Γ P := by
  exact (p.ex (olds H)).congr fun x =>
    ⟨fun ⟨_,t⟩ => t,fun t => ⟨NatPlus.wObj H,t⟩⟩

end Def
#print axioms Def.separate
#print axioms Def.head
end OmegaY.PTO.Gap.Thin.BoundedDef
