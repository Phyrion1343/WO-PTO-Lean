import OneYTruth.Gap.AuxNames

/-! A finite signed tableau for the auxiliary calculus. Universal
refutation uses a name absent from every environment in scope. No
omega-rule, semantic consequence rule or infinite proof tree is used.
Only atomic contradictions can close a leaf. -/
namespace OmegaY.PTO.Gap.Aux
open Function
variable {K r m : ℕ}

structure Claim (K r m : ℕ) where
  sign : Bool
  env : Env
  form : F K r m
  deriving Countable

abbrev Context (K r m : ℕ) := List (Claim K r m)
abbrev Theory (K r m : ℕ) := Set (F K r m)
abbrev Named (K r m : ℕ) := Frame K r m ℕ ℕ ℕ

namespace Claim
def Signed (d : Bool) (p : Prop) := if d then p else ¬p

theorem pos {p : Prop} : Signed true p ↔ p := Iff.rfl
theorem neg {p : Prop} : Signed false p ↔ ¬p := Iff.rfl
theorem flip (d : Bool) (p : Prop) : Signed (!d) p ↔ ¬Signed d p := by
  cases d <;> simp [Signed]

def sat (B : Named K r m) (v : Names) (c : Claim K r m) :=
  Signed c.sign (B.holds (v.subst (Env.read c.env)) c.form)

theorem at_id (B : Named K r m) (d : Bool) (σ : Env) (p : F K r m) :
    sat B Val.ident ⟨d,σ,p⟩ ↔ Signed d (B.holds (Env.read σ) p) := Iff.rfl

end Claim

def Fresh (s : Kind) (y : ℕ) (Γ : Context K r m) :=
  ∀ c ∈ Γ, Env.avoids c.env s y

theorem fresh (s : Kind) (Γ : Context K r m) : ∃ y, Fresh s y Γ := by
  obtain ⟨y,h⟩ := Env.fresh (Γ.map Claim.env) s
  exact ⟨y,fun c m => h _ (List.mem_map_of_mem m)⟩

def ConsistentAtoms (Γ : Context K r m) :=
  ∃ (B : Named K r m) (v : Names), ∀ d σ a, (⟨d,σ,.atom a⟩ : Claim K r m) ∈ Γ →
    Claim.Signed d (B.atom (v.subst (Env.read σ)) a)

inductive Refute (T : Theory K r m) : Context K r m → Prop
  | close {Γ} : ¬ConsistentAtoms Γ → Refute T Γ
  | cut {Γ} (σ : Env) (p : F K r m) :
      Refute T (⟨true,σ,p⟩ :: Γ) → Refute T (⟨false,σ,p⟩ :: Γ) → Refute T Γ
  | use {Γ p} (σ : Env) : p ∈ T → Refute T (⟨true,σ,p⟩ :: Γ) → Refute T Γ
  | arrow {Γ σ p q} : ⟨true,σ,.imp p q⟩ ∈ Γ →
      Refute T (⟨false,σ,p⟩ :: Γ) → Refute T (⟨true,σ,q⟩ :: Γ) → Refute T Γ
  | deny {Γ σ p q} : ⟨false,σ,.imp p q⟩ ∈ Γ →
      Refute T (⟨true,σ,p⟩ :: ⟨false,σ,q⟩ :: Γ) → Refute T Γ
  | inst {Γ σ s x p} (y : ℕ) : ⟨true,σ,.all s x p⟩ ∈ Γ →
      Refute T (⟨true,Env.put σ s x y,p⟩ :: Γ) → Refute T Γ
  | witness {Γ σ s x p} (y : ℕ) : ⟨false,σ,.all s x p⟩ ∈ Γ → Fresh s y Γ →
      Refute T (⟨false,Env.put σ s x y,p⟩ :: Γ) → Refute T Γ

variable {T : Theory K r m} {Γ : Context K r m}
open Claim

def Models (B : Named K r m) (T : Theory K r m) := ∀ p ∈ T, B.valid p

def Accepts (B : Named K r m) (v : Names) (Γ : Context K r m) :=
  ∀ c ∈ Γ, sat B v c

theorem Accepts.add {B : Named K r m} {v : Names} (h : Accepts B v Γ)
    {d : Bool} {σ : Env} {p : F K r m} (w : Signed d (B.holds (v.subst (Env.read σ)) p)) :
    Accepts B v (⟨d,σ,p⟩ :: Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|e
  · exact w
  · exact h _ e

theorem Accepts.freeze {B : Named K r m} {v : Names} (h : Accepts B v Γ)
    {s : Kind} {y : ℕ} (l : Fresh s y Γ) (z : ℕ) : Accepts B (v.write s y z) Γ := by
  intro c m
  rw [sat,Env.freeze (l _ m)]
  exact h _ m

theorem Refute.sound (d : Refute T Γ) (B : Named K r m) (m : Models B T)
    (v : Names) : ¬Accepts B v Γ := by
  induction d generalizing v with
  | close h =>
    exact fun a => h ⟨B,v,fun _ _ _ e => a _ e⟩
  | cut σ p _ _ l r =>
    intro a
    by_cases h : B.holds (v.subst (Env.read σ)) p
    · exact l v (a.add (pos.mpr h))
    · exact r v (a.add (neg.mpr h))
  | use σ p _ ih => exact fun a => ih v (a.add (pos.mpr (m _ p _)))
  | arrow h _ _ l r =>
    intro a
    exact l v (a.add (neg.mpr (fun u => r v (a.add (pos.mpr (pos.mp (a _ h) u))))))
  | deny h _ ih =>
    intro a
    obtain ⟨w,e⟩ := Classical.not_imp.mp (neg.mp (a _ h))
    exact ih v ((a.add (neg.mpr e)).add (pos.mpr w))
  | inst y h _ ih =>
    intro a
    apply ih v
    apply a.add
    rw [pos,Env.read_put,Val.subst_write]
    exact (Frame.all_names _ _ _ _ _).mp (pos.mp (a _ h)) _
  | witness y h f _ ih =>
    intro a
    have no := neg.mp (a _ h)
    apply no
    apply (Frame.all_names _ _ _ _ _).mpr
    intro z
    by_contra l
    apply ih (v.write _ y z)
    apply (a.freeze f z).add
    rw [neg,Env.read_put,Val.subst_write,Env.freeze (f _ h),Val.val_write,if_pos ⟨rfl,rfl⟩]
    exact l

theorem Refute.finite (d : Refute T Γ) : ∃ S : Theory K r m, S.Finite ∧ S ⊆ T ∧ Refute S Γ := by
  have mono {A D : Theory K r m} {L : Context K r m} (sub : A ⊆ D)
      (h : Refute A L) : Refute D L := by
    induction h with
    | close h => exact .close h
    | cut σ p _ _ l r => exact .cut σ p l r
    | use σ p _ ih => exact .use σ (sub p) ih
    | arrow h _ _ l r => exact .arrow h l r
    | deny h _ ih => exact .deny h ih
    | inst y h _ ih => exact .inst y h ih
    | witness y h f _ ih => exact .witness y h f ih
  induction d with
  | close h => exact ⟨∅,Set.finite_empty,Set.empty_subset _,.close h⟩
  | cut σ p _ _ l r =>
    obtain ⟨S,s,u,l⟩ := l
    obtain ⟨D,t,w,r⟩ := r
    exact ⟨_,s.union t,Set.union_subset u w,.cut σ p (mono Set.subset_union_left l)
      (mono Set.subset_union_right r)⟩
  | arrow h _ _ l r =>
    obtain ⟨S,s,u,l⟩ := l
    obtain ⟨D,t,w,r⟩ := r
    exact ⟨_,s.union t,Set.union_subset u w,.arrow h (mono Set.subset_union_left l)
      (mono Set.subset_union_right r)⟩
  | use σ p _ ih =>
    obtain ⟨S,s,u,d⟩ := ih
    exact ⟨_,s.insert _,Set.insert_subset p u,.use σ (Set.mem_insert _ _)
      (mono (Set.subset_insert _ _) d)⟩
  | deny h _ ih =>
    obtain ⟨S,s,u,d⟩ := ih
    exact ⟨_,s,u,.deny h d⟩
  | inst y h _ ih =>
    obtain ⟨S,s,u,d⟩ := ih
    exact ⟨_,s,u,.inst y h d⟩
  | witness y h f _ ih =>
    obtain ⟨S,s,u,d⟩ := ih
    exact ⟨_,s,u,.witness y h f d⟩

#print axioms Refute.sound
#print axioms Refute.finite
end OmegaY.PTO.Gap.Aux
