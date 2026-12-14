import OneYTruth.Gap.LateSyntax

/-!
# Evaluating standard formulas on a level of the name table

A fixed formula can be coded at a model's internal arity. Variables
are mapped to slots, and a new slot is appended for each binder.
The old parameters remain available under shadowing.
-/
namespace OmegaY.PTO.Gap.Thin.HeadClock.NameEval
open OneY.PairPTO.ACA.Second Reduct Formula Function NameCode
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)} {i j : Index H k}
    {n m d : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {φ : Formula}
    {σ : ℕ → S.level i} {τ : ℕ → Num V}


def FitsSlots (H : HeadData V) (n : Num V) (τ : ℕ → Num V) :=
  ∀ j, cast H (τ j) < cast H n

theorem FitsSlots.push (h : FitsSlots H n τ) (j : ℕ) :
    FitsSlots H (bump H n) (update τ j n) := by
  intro x
  by_cases e : x = j
  · subst x; rw [update_self]; exact bump_gt H n
  rw [update_of_ne e]
  exact (h _).trans (bump_gt H n)

def ReadsAs (S : Names.System (Index H k) (Symbol H k)) (i : Index H k)
    (R : Num V → Num V → Old V → Old V → Prop) (φ : Formula) :=
  ∀ n τ, FitsSlots H n τ → ∃ f, Well (part V) f (pos H n) ∧
    ∀ g, ListOf H i n g → ∀ σ, Matches S i g τ σ →
      (Sat H i R n f g ↔ NotationAt.holds S i σ φ)

theorem translate_eq (c : Realizes S i R) (u v : ℕ) :
    ReadsAs S i R (.eq u v) := by
  intro n τ h
  obtain ⟨p,r⟩ := Image.pair H.model (pos H (τ u)) (pos H (τ v))
  obtain ⟨f,l⟩ := node_at H n 0 p
  have w := check_atom (.inl rfl) l r (h _) (h _)
  refine ⟨f,w,?_⟩
  intro g z σ t
  obtain ⟨s,a,b⟩ := t u
  obtain ⟨y,e,q⟩ := t v
  rw [c.equal w z l r a e,b,q]
  exact Subtype.val_inj

theorem translate_mem (c : Realizes S i R) (u v : ℕ) :
    ReadsAs S i R (bel u v) := by
  intro n τ h
  obtain ⟨p,r⟩ := Image.pair H.model (pos H (τ u)) (pos H (τ v))
  obtain ⟨f,l⟩ := node_at H n 1 p
  have w := check_atom (.inr rfl) l r (h _) (h _)
  refine ⟨f,w,?_⟩
  intro g z σ t
  obtain ⟨s,a,b⟩ := t u
  obtain ⟨y,e,q⟩ := t v
  rw [c.member w z l r a e,b,q]
  rfl

theorem ReadsAs.neg (c : Realizes S i R) (w : ReadsAs S i R φ) :
    ReadsAs S i R (.neg φ) := by
  intro n τ h
  obtain ⟨p,hp,read⟩ := w n τ h
  obtain ⟨f,l⟩ := node_at H n 2 p
  have z := check_neg l hp
  refine ⟨f,z,fun g r σ t => ?_⟩
  exact (c.neg z r l).trans (not_congr (read g r σ t))

theorem ReadsAs.both {ψ : Formula} (c : Realizes S i R) (l : ReadsAs S i R φ)
    (r : ReadsAs S i R ψ) : ReadsAs S i R (.and φ ψ) := by
  intro n τ h
  obtain ⟨a,ha,read⟩ := l n τ h
  obtain ⟨b,hb,test⟩ := r n τ h
  obtain ⟨p,u⟩ := Image.pair H.model a b
  obtain ⟨f,w⟩ := node_at H n 3 p
  have z := check_and w u ha hb
  refine ⟨f,z,fun g l σ t => ?_⟩
  exact (c.both z l w u).trans (and_congr (read g l σ t) (test g l σ t))

theorem ReadsAs.ex (c : Realizes S i R) (stage : S.stage = Prod.fst)
    (u : ℕ) (w : ReadsAs S i R φ) : ReadsAs S i R (.ex u φ) := by
  intro n τ h
  obtain ⟨p,hp,read⟩ := w _ _ (h.push u)
  obtain ⟨f,l⟩ := node_at H n 4 p
  have z := check_ex l hp
  refine ⟨f,z,fun g r σ t => ?_⟩
  rw [c.ex z r l]
  constructor
  · rintro ⟨s,b,q,a,e⟩
    let x : S.level i := ⟨S.name s,s,by rw [stage]; exact b,rfl⟩
    exact ⟨x,(read _ (a.keeps r b) _ (t.push a x rfl u)).mp e⟩
  rintro ⟨x,b⟩
  obtain ⟨s,k,e⟩ := x.property
  rw [stage] at k
  obtain ⟨q,a,d⟩ := r.append (s := s) k
  exact ⟨s,k,q,a,(read _ d _ (t.push a x e u)).mpr b⟩

theorem translate (c : Realizes S i R) (stage : S.stage = Prod.fst) (h : Matrix false φ) :
    ReadsAs S i R φ := by
  induction h with
  | eq a b => exact translate_eq c a b
  | mem a b => exact translate_mem c a b
  | neg _ t => exact t.neg c
  | both _ _ t u => exact t.both c u
  | exists' j _ _ t => exact t.ex c stage j
  | bd a b _ _ t => exact ((translate_mem c a b).both c t).ex c stage a

#print axioms translate
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
