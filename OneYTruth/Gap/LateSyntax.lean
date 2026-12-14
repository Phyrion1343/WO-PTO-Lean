import OneYTruth.Gap.NameLate
import OneYTruth.Gap.EarlyCut

/-! Coding each external formula at arbitrary internal arity, without
taking the standard part of a valuation or of a truth predicate. -/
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

theorem node_at (H : HeadData V) (n : Num V) (u : ℕ) (p : Old V) :
    ∃ f, Node (part V) f (pos H n) u p := by
  obtain ⟨c,w,m⟩ := Check.in_omega H u
  let z : Old V := ⟨c,H.num_old ⟨_,m⟩⟩
  obtain ⟨b,t⟩ := Image.pair H.model z p
  obtain ⟨f,h⟩ := Image.pair H.model (pos H n) b
  exact ⟨_,_,_,h,t,((Parse.Bound.includeHead H).numeral u z).mpr w⟩

theorem arity_finite (H : HeadData V) (n : Num V) : Parse.FiniteOrd V (pos H n).val :=
  fun _ e => H.least.2 _ e _ ((H.numbers _).mp n.property)

theorem check_atom {u : ℕ} {x y : Num V} (e : u = 0 ∨ u = 1)
    (h : Node (part V) f (pos H n) u p)
    (r : Graph.Pair (part V) p (pos H x) (pos H y)) (l : cast H x < cast H n)
    (t : cast H y < cast H n) : Well (part V) f (pos H n) := by
  let B := Parse.Bound.includeHead H
  have b := (B.node _ _ _ _).mp h
  apply (Parse.head_well H _ _).mpr
  exact Parse.well_atom H (arity_finite H n) (p := p.val)
    (by rcases e with rfl|rfl; exact .inl b; exact .inr b) ((B.pair _ _ _).mp r) l t

theorem check_neg (h : Node (part V) f (pos H n) 2 p)
    (w : Well (part V) p (pos H n)) : Well (part V) f (pos H n) :=
  (Parse.head_well H _ _).mpr (Parse.well_not H (arity_finite H n)
    (((Parse.Bound.includeHead H).node _ _ _ _).mp h) ((Parse.head_well H _ _).mp w))

theorem check_and (h : Node (part V) f (pos H n) 3 p)
    (r : Graph.Pair (part V) p a b) (l : Well (part V) a (pos H n))
    (t : Well (part V) b (pos H n)) : Well (part V) f (pos H n) := by
  let B := Parse.Bound.includeHead H
  exact (Parse.head_well H _ _).mpr (Parse.well_and H (arity_finite H n)
    ((B.node _ _ _ _).mp h) ((B.pair _ _ _).mp r)
    ((Parse.head_well H _ _).mp l) ((Parse.head_well H _ _).mp t))

theorem check_ex (h : Node (part V) f (pos H n) 4 p)
    (w : Well (part V) p (pos H (bump H n))) : Well (part V) f (pos H n) := by
  let B := Parse.Bound.includeHead H
  exact (Parse.head_well H _ _).mpr (Parse.well_ex H (arity_finite H n)
    ((B.node _ _ _ _).mp h) ((B.succ _ _).mp (pos_bump H n))
    ((Parse.head_well H _ _).mp w))

def Matches (S : Names.System (Index H k) (Symbol H k)) (i : Index H k)
    (g : Old V) (τ : ℕ → Num V) (σ : ℕ → S.level i) :=
  ∀ j, ∃ s, Read H g (τ j) s ∧ S.name s = (σ j).val

theorem Matches.push (h : Matches S i g τ σ) (l : Push H g n s q)
    (z : S.level i) (e : S.name s = z.val) (j : ℕ) :
    Matches S i q (update τ j n) (update σ j z) := by
  intro u
  by_cases a : u = j
  · subst u; rw [update_self,update_self]
    exact ⟨_,(l.read _ _).mpr (.inr ⟨rfl,rfl⟩),e⟩
  rw [update_of_ne a,update_of_ne a]
  obtain ⟨t,r,m⟩ := h u
  exact ⟨_,(l.read _ _).mpr (.inl r),m⟩

#print axioms check_ex
end OmegaY.PTO.Gap.Thin.HeadClock.NameEval
