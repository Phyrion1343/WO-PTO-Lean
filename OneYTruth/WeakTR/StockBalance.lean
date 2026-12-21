import OneYTruth.WeakTR.SplitCopies

/-! Exact bottom-row growth law for a visible family, with no assumptions on the number of copies. -/
namespace OneY.WeakTR
open Numeric PairPTO PairPTO.Native

namespace Seed
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000

variable {s u : ZeroY.Expr} {a H p x y z n b i j r N m : ℕ}

variable {c k : ℕ} {e : Entry} {f g : ℕ → ℕ}
variable {t v : ZeroY.Expr} {l o w : ℕ}

theorem Second.before_all (d : Shape s) (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c)
    (m : y ∈ children s a x) : y ≤ c := by
  obtain ⟨l,e⟩ := child_iff.mp m
  have ne : y ≠ last s := fun he =>
    (by decide : (2:ℕ) ≠ 1) (e.1.profile.2.1.symm.trans (he.symm ▸ (d.one_step h).2.1))
  exact q.is_final h t e (by unfold last at *;omega)

theorem Second.balance (d : Shape s) (h : Hit s 0 0 c)
    (t : Front s a x) (q : Second s a x c) (N : ℕ) :
    (children (expand s N) a x).card = (children s a x).card + N := by
  let f i := column h i c
  let m := (Finset.range (N+1)).image f
  let v := (children s a x).erase c
  have k := cut_left h
  have eq : children (expand s N) a x = v ∪ m := by
    ext y
    rw [q.substitute d h t,Finset.mem_union,Finset.mem_image,Finset.mem_erase]
    have u : y < c ∧ y ∈ children s a x ↔ y ≠ c ∧ y ∈ children s a x :=
      ⟨fun r => ⟨r.1.ne,r.2⟩,fun r => ⟨lt_of_le_of_ne (q.before_all d h t r.2) r.1,r.2⟩⟩
    exact or_congr u (exists_congr fun _ => and_congr
      (by rw [Finset.mem_range];exact Nat.lt_succ_iff.symm) Iff.rfl)
  have dis : Disjoint v m := by
    apply Finset.disjoint_left.mpr
    intro y e r
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp r
    obtain ⟨a₁,a₂⟩ := Finset.mem_erase.mp e
    have w := lt_of_le_of_ne (q.before_all d h t a₂) a₁
    unfold f at w
    rw [Cold.move h le_rfl] at w
    omega
  have inj : StrictMono f := fun _ _ e => batch_before h le_rfl k le_rfl k e
  have count : m.card = N+1 := (Finset.card_image_of_injective _ inj.injective).trans
    (Finset.card_range _)
  have r₀ : c ∈ children s a x := child_iff.mpr ⟨k.trans_le (Nat.sub_le _ _),q⟩
  have old : v.card + 1 = (children s a x).card := Finset.card_erase_add_one r₀
  rw [eq,Finset.card_union_of_disjoint dis,count]
  omega

#print axioms Second.balance

end Seed

end OneY.WeakTR
