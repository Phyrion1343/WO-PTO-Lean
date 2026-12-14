import OneYTruth.Gap.AuxSyntax
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Logic.Encodable.Pi


/-! Finitely supported environments for three-sorted ground sequents.
Updating a bound variable makes no change to any other slot. -/
namespace OmegaY.PTO.Gap.Aux
open Function
variable {K r m : ℕ}

instance : Finite Kind := by
  apply Finite.of_injective (fun k : Kind => match k with | .num => (0 : Fin 3) | .set => 1 | .ord => 2)
  intro i j
  cases i <;> cases j <;> decide

abbrev Env := Kind → ℕ →₀ ℕ

instance : Countable (ℕ →₀ ℕ) := by
  classical
  letI : Countable (Finset (ℕ × ℕ)) := Function.Injective.countable (f := Finset.toList) (by
    intro a b e
    simpa using congrArg List.toFinset e)
  apply Function.Injective.countable (f := fun f : ℕ →₀ ℕ => f.support.image fun i => (i,f i))
  intro f g h
  dsimp only at h
  ext i
  by_cases e : f i = 0
  · by_contra ne
    have u : (i,g i) ∈ f.support.image (fun j => (j,f j)) := by
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr (fun he => ne (e.trans he.symm)),rfl⟩
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp u
    obtain ⟨rfl,d⟩ := Prod.mk.inj eq
    exact ne d
  have u : (i,f i) ∈ g.support.image (fun j => (j,g j)) := by
    rw [← h]
    exact Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr e,rfl⟩
  obtain ⟨j,_,eq⟩ := Finset.mem_image.mp u
  obtain ⟨rfl,d⟩ := Prod.mk.inj eq
  exact d.symm

namespace Env
def read (σ : Env) : Names := ⟨σ .num,σ .set,σ .ord⟩
noncomputable def put (σ : Env) (s : Kind) (x n : ℕ) : Env :=
  update σ s ((σ s).update x n)

theorem read_put (σ : Env) (s : Kind) (x n : ℕ) :
    read (put σ s x n) = (read σ).write s x n := by
  cases s <;> simp [read,put,Val.write,Finsupp.coe_update]

theorem read_eq (σ : Env) (s : Kind) (x : ℕ) :
    (read σ).value s x = σ s x := by cases s <;> rfl

def avoids (σ : Env) (s : Kind) (y : ℕ) := ∀ i, σ s i ≠ y

theorem freeze {σ : Env} {s : Kind} {y : ℕ} (a : avoids σ s y)
    (v : Names) (z : ℕ) : (v.write s y z).subst (read σ) = v.subst (read σ) := by
  cases s <;> simp [Val.write,Val.subst,read,funext_iff,comp_apply,
    update_of_ne (a _)]

theorem fresh (L : List Env) (s : Kind) : ∃ y, ∀ σ ∈ L, avoids σ s y := by
  classical
  let t := insert 0 (L.toFinset.biUnion (fun σ => (σ s).support.image (σ s)))
  obtain ⟨y,h⟩ := Infinite.exists_notMem_finset t
  refine ⟨y,fun σ m i e => h ?_⟩
  by_cases z : σ s i = 0
  · exact Finset.mem_insert.mpr (.inl (e.symm.trans z))
  exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
    ⟨σ,List.mem_toFinset.mpr m,Finset.mem_image.mpr ⟨i,Finsupp.mem_support_iff.mpr z,e⟩⟩))

end Env

namespace Atom

def ground (σ : Names) : Atom K r m → Atom K r m
  | .bot => .bot
  | .numEq x y => .numEq (σ.num x) (σ.num y)
  | .test i x y => .test i (σ.num x) (σ.num y)
  | .mem x X => .mem (σ.num x) (σ.real X)
  | .same x y => .same (σ.ord x) (σ.ord y)
  | .below x y => .below (σ.ord x) (σ.ord y)
  | .legal u => .legal (σ.ord ∘ u)
  | .past u t => .past (σ.ord ∘ u) (σ.ord ∘ t)
  | .call i u a => .call i (σ.ord ∘ u) (σ.arg a)

theorem realize {N R O : Type} (B : Frame K r m N R O) (v : Val N R O) (σ : Names)
    (a : Atom K r m) : B.atom v (a.ground σ) ↔ B.atom (v.subst σ) a := by
  cases a <;> rfl

def primitive : Atom K r m → Prop
  | .legal _ | .past _ _ => False
  | _ => True

noncomputable def keys (u t : Keys K ℕ) : Finset (Atom K r m) := by
  classical
  exact Finset.univ.biUnion (fun i => Finset.univ.biUnion fun j =>
    {Atom.same (u i) (t j),Atom.below (u i) (t j)})

open scoped Classical in
noncomputable def deps : Atom K r m → Finset (Atom K r m)
  | .legal u => keys u u
  | .past u t => keys u u ∪ keys u t
  | a => {a}

theorem keys_primitive (u t : Keys K ℕ) (a : Atom K r m) (h : a ∈ keys u t) : a.primitive := by
  classical
  simp only [keys,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with ⟨_,_,_,_,rfl|rfl⟩ <;> trivial

theorem deps_primitive (a b : Atom K r m) (h : b ∈ a.deps) : b.primitive := by
  classical
  cases a with
  | legal => exact keys_primitive _ _ b h
  | past =>
    rcases Finset.mem_union.mp h with g|g <;> exact keys_primitive _ _ b g
  | _ => simp only [deps,Finset.mem_singleton] at h; subst b; trivial

abbrev Raw (K r m : ℕ) := Frame K r m ℕ ℕ ℕ

theorem agree_keys (B C : Raw K r m) (u t : Keys K ℕ)
    (h : ∀ a ∈ keys u t, B.atom Val.ident a ↔ C.atom Val.ident a) (i j : Fin (K+1)) :
    (B.eqO (u i) (t j) ↔ C.eqO (u i) (t j)) ∧ (B.lt (u i) (t j) ↔ C.lt (u i) (t j)) := by
  classical
  exact ⟨h (.same _ _) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp⟩⟩),
    h (.below _ _) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp⟩⟩)⟩

theorem agree_legal (B C : Raw K r m) (u : Keys K ℕ)
    (h : ∀ a ∈ keys u u, B.atom Val.ident a ↔ C.atom Val.ident a) : B.legal u ↔ C.legal u :=
  forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
    or_congr (agree_keys B C u u h i j).2 (agree_keys B C u u h i j).1

theorem agree (B C : Raw K r m) (a : Atom K r m)
    (h : ∀ b ∈ a.deps, B.atom Val.ident b ↔ C.atom Val.ident b) :
    B.atom Val.ident a ↔ C.atom Val.ident a := by
  classical
  cases a with
  | legal u => exact agree_legal B C u h
  | past u t =>
    have e := agree_keys B C u t (fun b hb => h b (Finset.mem_union_right _ hb))
    exact and_congr (agree_legal B C u (fun b hb => h b (Finset.mem_union_left _ hb)))
      (exists_congr fun i => and_congr
        (forall_congr' fun j => imp_congr_right fun _ => (e j j).1) (e i i).2)
  | _ => exact h _ (by simp [deps])

end Atom
#print axioms Atom.agree
end OmegaY.PTO.Gap.Aux
