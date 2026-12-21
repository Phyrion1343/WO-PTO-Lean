import OneYTruth.WeakTR.Grounded

/-! Discharge the two special tableau rules into an ordinary logical proof from a finite list. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

namespace Book
open Claim

variable {p q : Form} {σ : Env} {s : Kind} {x y : ℕ} {Γ : Sheet}

def Clean (Γ : Sheet) : Prop := ∀ t ∈ Γ, Low t.form
def Listed (Γ : Sheet) : Prop := ∀ t ∈ Γ, t.sign = true ∧ Clause t.env t.form
def From (Γ H : Sheet) :=
  ∀ Θ : Sheet, Γ ⊆ Θ → H ⊆ Θ → Refute ∅ Θ

theorem Clean.add {d} (a : Clean Γ) (h : Low p) : Clean (⟨d,σ,p⟩ :: Γ) := by
  intro c m
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  exact a _ m

theorem clear (σ s x p y) :
    Env.put (seatPick σ s x p) s x y = Env.put σ s x y := by
  simp [seatPick,Env.put]

theorem opposite (m : (⟨false,σ,.all s x p⟩ : Line) ∈ Γ)
    (n : (⟨true,seatPick σ s x p,.all s x p⟩ : Line) ∈ Γ) : Refute ∅ Γ := by
  obtain ⟨y,f⟩ := fresh s Γ
  apply Refute.witness y m f
  apply Refute.inst y (List.mem_cons_of_mem _ n)
  rw [clear]
  exact Filter.clash List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

theorem both {p q : Form} (l : Low (.imp p q)) : Low p ∧ Low q := by
  cases l
  exact ⟨by assumption,by assumption⟩

theorem parts (l : Low (.all s x p)) : s ≠ .ord ∧ Low p := by
  cases l <;> exact ⟨by decide,by assumption⟩

theorem Proof.inventory (h : Proof Γ) (a : Clean Γ) : ∃ H, Listed H ∧ From Γ H := by
  induction h with
  | close e =>
    refine ⟨[],by simp [Listed],fun Θ s _ => .close ?_⟩
    rintro ⟨B,v,t⟩
    exact e ⟨B,v,fun _ _ _ m => t _ _ _ (s m)⟩
  | @use Γ σ p c _ ih =>
    obtain ⟨H,l,r⟩ := ih (a.add c.low)
    refine ⟨⟨true,σ,p⟩ :: H,?_,fun Θ s k => r Θ
      (List.cons_subset.mpr ⟨k List.mem_cons_self,s⟩) (List.cons_subset.mp k).2⟩
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨rfl,c⟩
    exact l _ m
  | arrow e _ _ left right =>
    obtain ⟨lp,lq⟩ := both (a _ e)
    obtain ⟨H,l,r⟩ := left (a.add lp)
    obtain ⟨K,u,w⟩ := right (a.add lq)
    refine ⟨H ++ K,?_,fun Θ s k => .arrow (s e) (r _ (List.cons_subset_cons _ s)
      (fun {_} m => List.mem_cons_of_mem _ (k (List.mem_append_left _ m))))
      (w _ (List.cons_subset_cons _ s) (fun {_} m => List.mem_cons_of_mem _ (k (List.mem_append_right _ m))))⟩
    exact fun t m => (List.mem_append.mp m).elim (l t) (u t)
  | deny e _ ih =>
    obtain ⟨lp,lq⟩ := both (a _ e)
    obtain ⟨H,l,r⟩ := ih ((a.add lq).add lp)
    exact ⟨H,l,fun Θ s k => .deny (s e) (r _ (List.cons_subset_cons _ (List.cons_subset_cons _ s))
      (fun {_} m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (k m))))⟩
  | inst y e _ ih =>
    obtain ⟨H,l,r⟩ := ih (a.add (parts (a _ e)).2)
    exact ⟨H,l,fun Θ s k => .inst y (s e) (r _ (List.cons_subset_cons _ s)
      (fun {_} m => List.mem_cons_of_mem _ (k m)))⟩
  | @counter Γ σ s x p e _ ih =>
    obtain ⟨n,b⟩ := parts (a _ e)
    obtain ⟨H,l,r⟩ := ih (a.add b)
    let w : Line := ⟨true,seatPick σ s x p,.imp p (.all s x p)⟩
    refine ⟨w :: H,?_,?_⟩
    · intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨rfl,.choose σ s x n b⟩
      exact l _ m
    intro Θ i k
    obtain ⟨m,j⟩ := List.cons_subset.mp k
    apply Refute.arrow m
    · exact r _ (List.cons_subset_cons _ i) (fun {_} u => List.mem_cons_of_mem _ (j u))
    exact opposite (List.mem_cons_of_mem _ (i e)) List.mem_cons_self

theorem inventory {P : Presentation} (h : Proof (target P)) :
    ∃ H : Sheet, Listed H ∧ Refute ∅ (target P ++ H) := by
  obtain ⟨H,l,r⟩ := h.inventory (by
    intro t a
    obtain rfl := List.mem_singleton.mp a
    exact .numbers _)
  exact ⟨H,l,r _ (fun {_} m => List.mem_append_left _ m) (fun {_} m => List.mem_append_right _ m)⟩

#print axioms inventory

end Book

end OneY.WeakTR.Source
