import OneYTruth.Gap.AuxOrdinal

/-! Simultaneous renaming with fresh binders and no restrictions on
coinciding free names. New bound slots can be chosen above a given
finite reserve to accommodate the hidden stage in a recursion body. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}


namespace F
def width (p : F K r m) := p.slots.sup id + 1

theorem below_width {s : Kind} {i : ℕ} {p : F K r m} (h : p.free s i) : i < p.width :=
  Nat.lt_add_one_of_le (Finset.le_sup (f:=id) (p.free_slot h))

def freshBind (p : F K r m) (σ : Names) (s : Kind) :=
  max K (p.slots.sup (σ.value s)) + 1

theorem avoids (p : F K r m) (σ : Names) {s : Kind} {i : ℕ} (l : p.free s i) :
    σ.value s i ≠ p.freshBind σ s := by
  have t := Finset.le_sup (f:=σ.value s) (p.free_slot l)
  unfold freshBind
  omega

def rename (σ : Names) : F K r m → F K r m
  | .atom a => .atom (a.ground σ)
  | .imp p q => (p.rename σ).imp (q.rename σ)
  | .all s i p => .all s (p.freshBind σ s) (p.rename (σ.write s i (p.freshBind σ s)))

theorem rename_clean (p : F K r m) (σ : Names) : (p.rename σ).clean := by
  induction p generalizing σ with
  | atom => trivial
  | imp p q a b => exact ⟨a _,b _⟩
  | all s x p ih => exact ⟨fun _ => by unfold freshBind; omega,ih _⟩

theorem rename_spec (p : F K r m) (B : Frame K r m N R O) (v : Val N R O) (σ : Names) :
    B.holds v (p.rename σ) ↔ B.holds (v.subst σ) p := by
  induction p generalizing σ v with
  | atom a => exact a.realize B v σ
  | imp p q l r => exact imp_congr (l _ _) (r _ _)
  | all s i p ih =>
    cases s <;> rw [rename,Frame.holds,Frame.holds] <;>
      refine forall_congr' fun z => (ih _ _).trans (Match.holds _ _ ?_)
    · refine ⟨fun j t => ?_,fun _ _ => rfl,fun _ _ => rfl⟩
      have n : σ.num j ≠ p.freshBind σ .num := p.avoids σ t
      by_cases e : j = i <;> simp [Val.subst,Val.write,e,n]
    · refine ⟨fun _ _ => rfl,fun j t => ?_,fun _ _ => rfl⟩
      have n : σ.real j ≠ p.freshBind σ .set := p.avoids σ t
      by_cases e : j = i <;> simp [Val.subst,Val.write,e,n]
    · refine ⟨fun _ _ => rfl,fun _ _ => rfl,fun j t => ?_⟩
      have n : σ.ord j ≠ p.freshBind σ .ord := p.avoids σ t
      by_cases e : j = i <;> simp [Val.subst,Val.write,e,n]

theorem rename_earlier (p : F K r m) (σ : Names) (i : Fin r)
    (h : Continuations.earlierSymbols i p.shape) :
    Continuations.earlierSymbols i (p.rename σ).shape := by
  induction p generalizing σ with
  | atom a => cases a <;> exact h
  | imp p q a b => exact ⟨a _ h.1,b _ h.2⟩
  | all s x p ih => exact ih _ h

theorem rename_free (p : F K r m) (σ : Names) (s : Kind) (j : ℕ)
    (h : (p.rename σ).free s j) : ∃ i, p.free s i ∧ σ.value s i = j := by
  induction p generalizing σ with
  | atom a =>
    cases a <;> cases s <;> simp [rename,free,Atom.used,Atom.ground,Val.arg,Val.value] at * <;> grind
  | imp p q l r =>
    rcases h with h|h
    · obtain ⟨i,m,t⟩ := l _ h
      exact ⟨i,.inl m,t⟩
    obtain ⟨i,m,t⟩ := r _ h
    exact ⟨i,.inr m,t⟩
  | all u x p ih =>
    rw [rename,free] at h
    obtain ⟨i,m,t⟩ := ih _ h.2
    rw [Val.val_write] at t
    split at t
    · rename_i g
      exact (h.1 g.1.symm t.symm).elim
    rename_i g
    exact ⟨i,⟨fun e f => g ⟨e.symm,f⟩,m⟩,t⟩

end F
#print axioms F.rename_spec
#print axioms F.rename_free
end OmegaY.PTO.Gap.Aux
