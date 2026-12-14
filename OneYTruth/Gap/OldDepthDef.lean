import OneYTruth.Gap.OldChild

/-! Upper bounds are witnessed by a finite descent labeling closed
under both children. Independent certificates can be joined without
any coherence requirement. Only the least upper bound is used for
pricing. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldSyntax
open Reduct Function OldDef Parse
open NameCode (pos pos_inj pos_bump pos_mem)
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {f p q a b c x y d : Old V} {n m i j : Num V} {u v : ℕ}


def Safe (V : ℕ → U → U → Prop) (g : U) :=
  ∀ x d, Graph.Entry V g x d → ∀ y, Child V x y →
    ∃ e, Mem V e d ∧ Graph.Entry V g y e

def Bound (V : ℕ → U → U → Prop) (f d : U) :=
  ∃ g, Safe V g ∧ Graph.Entry V g f d

def HasBound (H : HeadData V) (f : Old V) :=
  ∃ i, Bound (part V) f (pos H i)

def Depth (H : HeadData V) (n : Num V) (f : Old V) (d : Num V) :=
  Well (part V) f (pos H n) ∧ Bound (part V) f (pos H d) ∧
  ∀ i, cast H i < cast H d → ¬Bound (part V) f (pos H i)

namespace Form

variable {X Y : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {π : Arr Y X}
    {p f g t : Var X} {a b d : Arr X Number}

theorem node (c : Term Γ f) (l : Term Γ g) (k : ℕ) (h : Term Γ p) :
    Def Γ (fun B x => Node (part B.V) (f B x) (g B x) k (p B x)) := by
  refine ⟨_,Parse.node_matrix 0 1 k 2,fun i => if i = 0 then f else if i = 1 then g else p,?_,?_⟩
  · intro i _; dsimp only; split_ifs <;> assumption
  exact fun _ _ => Parse.node_real 0 1 k 2

theorem well (c : Term Γ f) (l : Term Γ g) :
    Def Γ (fun B x => Well (part B.V) (f B x) (g B x)) := by
  refine ⟨_,Parse.well_matrix 0 1,fun i => if i = 0 then f else g,?_,?_⟩
  · intro i _; dsimp only; split <;> assumption
  exact fun _ _ => Parse.well_real 0 1

theorem child (h : Term Γ f) (t : Term Γ g) :
    Def Γ (fun B x => Child (part B.V) (f B x) (g B x)) := by
  apply Def.exObj
  intro Y Δ π m n a
  apply Def.or (node (m h) a 2 (m t))
  apply Def.or (node (m h) a 4 (m t))
  apply Def.exObj
  intro Z Θ ρ q p b
  apply Def.and (node (q (m h)) (q a) 3 b)
  apply Def.exObj
  intro W Ω τ r y u
  apply Def.exObj
  intro A I σ s z v
  exact (Def.pair (s (r b)) (s u) v).and ((Def.eq (s (r (q (m t)))) (s u)).or
    (Def.eq (s (r (q (m t)))) v))

theorem safe (l : Term Γ g) :
    Def Γ (fun B x => Safe (part B.V) (g B x)) := by
  apply Def.allObj
  intro Y Δ π m x a
  apply Def.allObj
  intro Z Θ ρ q d b
  apply Def.imp (Def.entry (q (m l)) (q a) b)
  apply Def.allObj
  intro W Ω τ r y u
  apply Def.imp (child (r (q a)) u)
  apply Def.exObj
  intro A I σ s e v
  exact (Def.mem v (s (r b))).and (Def.entry (s (r (q (m l)))) (s u) v)

theorem bound (c : Term Γ f) (l : Term Γ g) :
    Def Γ (fun B x => Bound (part B.V) (f B x) (g B x)) := by
  apply Def.exObj
  intro Y Δ π m z h
  exact (safe h).and (Def.entry h (m c) (m l))

theorem hasBound (c : Term Γ f) : Def Γ (fun B x => HasBound B.H (f B x)) := by
  apply Def.exNum
  intro Y Δ π m i t
  exact bound (m c) t

theorem depth (n : Term Γ (fun B x => num B (a B x))) (c : Term Γ f)
    (l : Term Γ (fun B x => num B (d B x))) :
    Def Γ (fun B x => Depth B.H (a B x) (f B x) (d B x)) := by
  apply Def.and (well c n)
  apply Def.and (bound c l)
  apply Def.allNum
  intro Y Δ π m i t
  exact (Def.mem t (m l)).imp (bound (m c) t).neg

end Form

variable {S : Type} {Ω : Set (S → U)} {h : S → Old V} {r : S → Num V}

theorem bound_ambient (H : HeadData V) (x : BoundedDef.Term Ω (fun s => (h s).val))
    (t : BoundedDef.Term Ω (fun s => (r s).val)) :
    BoundedDef.Def V Ω (fun s => Bound (part V) (h s) (pos H (r s))) := by
  let X := fun B => Obj B × Number B
  let Γ := NameCode.scope (X:=X) ⟨U,V,H⟩ Ω (fun s => (h s,r s))
  have a : Term Γ (fun _ y => y.1) := x
  have b : Term Γ (fun B y => num B y.2) := t
  exact NameCode.applyAt (Form.bound a b)

theorem hasBound_ambient (H : HeadData V) (x : BoundedDef.Term Ω (fun s => (h s).val)) :
    BoundedDef.Def V Ω (fun s => HasBound H (h s)) := by
  let Γ := NameCode.scope (X:=Obj) ⟨U,V,H⟩ Ω h
  have a : Term Γ (fun _ y => y) := x
  exact NameCode.applyAt (Form.hasBound a)

#print axioms Form.depth
end OmegaY.PTO.Gap.Thin.HeadClock.OldSyntax
