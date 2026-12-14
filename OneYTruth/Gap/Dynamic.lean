import OneYTruth.Gap.Allocation

/-!
# Dynamic reserve for ordinal induction (§5.1)

The ordinary entry may receive the parameter after its old reserve. Only
after the first reflection do we set the recursion price using its new
block. A smaller parameter can reset the slot counter without a fictitious
execution step. Every actual allocation strictly decreases the endpoint.
-/
namespace OmegaY.PTO.Gap.Dynamic
open OmegaY.Keys Allocation

universe u v
variable {K L n r m i j : ℕ} {X : Type u} [LinearOrder X]
  {O : Type v} [LinearOrder O] {W : Bands (K+1) r X} {a z : O}
  {x b : X} {q : Key (K+1) X} {f g : Fin n → X} {c : Fin n}
  {d t : Fin (L+1)}

def price (K : ℕ) (p : OBlock.Packing L O X) (a : O) (d : Fin (L+1)) : Key (K+1) X :=
  p.slot (fun _ => a) d

def tag (K : ℕ) (p : OBlock.Packing L O (Fin n)) (a : O) (d : Fin (L+1)) :
    Template (K+1) n := p.slotTemplate (fun _ => a) d

theorem legal (p : OBlock.Packing L O X) (a : O) (d : Fin (L+1)) :
    Fits (price K p a d) (p.block a (Fin.last L)) :=
  p.slot_fits (fun _ => a) (fun _ _ _ => le_rfl) _ le_rfl

theorem reset_lt (p : OBlock.Packing L O X) (h : z < a) :
    price K p z t < price K p a d := by
  apply p.slot_earlier
  exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim,h⟩

/-- Re-entry reuses the very same reserve edge at a new, strictly lower
price. The small block is entirely below the reserve. -/
theorem reenter (p : OBlock.Packing L O X)
    (reserve : W.R i (price K p a d) x b) (h : z < a) (t : Fin (L+1)) :
    p.block z (Fin.last L) < x ∧ W.R i (price K p z t) x b := by
  have bd : p.block a d ≤ x := by
    apply (W.valid reserve).2.1.2 (Fin.last K)
    simp [price,OBlock.Packing.slot]
  have prev := (p.across h (Fin.last L) d).trans_le bd
  exact ⟨prev,W.weaken reserve (fit_later (legal p z t) prev.le) (reset_lt p h).le⟩

/-- A reserve captured in a closure retains the complete dynamic parameter
and its correct price after any internal reflection. -/
theorem preserve (p : OBlock.Packing L O (Fin n)) {y w : Fin n}
    (sf : StrictMono f) (step : Reflected W f g c j q b)
    (reserve : W.R i (price K (p.relabel f sf) a d) (f y) (f w))
    (before : p.block a (Fin.last L) < y) :
    (p.relabel g step.mono).block a (Fin.last L) < g y ∧
    W.R i (price K (p.relabel g step.mono) a d) (g y) (g w) :=
  ⟨step.mono before,step.inner i (tag K p a d) y w reserve⟩

/-- The next block price is computed from the copy, even if the
original parameter followed the ordinary reserve. -/
theorem allocate_with (p : OBlock.Packing L O (Fin n)) (a : O)
    (t : Fin (L+1)) (strong : Strong W) (sf : StrictMono f) (bd : ∀ y, f y < b)
    (control : W.R i q (f c) b)
    (less : ∀ (g : Fin n → X) (step : Reflected W f g c i q b),
        Earlier j (price K (p.relabel g step.mono) a t) i q) (m : ℕ) :
    ∃ (g : Fin n → X) (step : Reflected W f g c i q b) (e : X) (v : Fin m → X),
      f c < b ∧ g (p.block a (Fin.last L)) < e ∧
      Spawned W g (f c) j (price K (p.relabel g step.mono) a t) e v := by
  obtain ⟨g,step⟩ := reflect sf bd control
  obtain ⟨e,v,h⟩ := allocate_template strong control step (tag K p a t)
    (less g step) (legal (p.relabel g step.mono) a t).1 m
  exact ⟨g,step,e,v,bd c,h.prior _,h⟩

theorem enter (p : OBlock.Packing L O (Fin n)) (a : O) (strong : Strong W)
    (sf : StrictMono f) (bd : ∀ y, f y < b)
    (control : W.R i q (f c) b) (lower : j < i) :
    ∃ (g : Fin n → X) (step : Reflected W f g c i q b) (e : X),
      f c < b ∧ g (p.block a (Fin.last L)) < e ∧
      W.R j (price K (p.relabel g step.mono) a (Fin.last L)) e (f c) := by
  obtain ⟨g,h,e,_,l,prior,slots⟩ := allocate_with (j:=j) p a (Fin.last L)
    strong sf bd control (fun _ _ => .inl lower) 0
  exact ⟨g,h,e,l,prior,slots.reserve⟩

/-- A dynamic allocation freezes every coordinate of its own block.
The statement quantifies over the number of fresh records. -/
theorem descend (p : OBlock.Packing L O (Fin n)) (a : O) (strong : Strong W)
    (sf : StrictMono f) (bd : ∀ y, f y < b)
    (control : W.R i (price K (p.relabel f sf) a d) (f c) b)
    (prior : p.block a (Fin.last L) < c) (lt : t < d) (m : ℕ) :
    ∃ (g : Fin n → X) (e : X) (v : Fin m → X),
      Reflected W f g c i (price K (p.relabel f sf) a d) b ∧
      f c < b ∧ (∀ u, g (p.block a u) = f (p.block a u)) ∧
      Spawned W g (f c) i (price K (p.relabel f sf) a t) e v := by
  obtain ⟨g,step⟩ := reflect sf bd control
  have fix (u : Fin (L+1)) := step.fix _ (((p.inside a).monotone (Fin.le_last u)).trans_lt prior)
  have eq : price K (p.relabel g step.mono) a t = price K (p.relabel f sf) a t := by
    funext l
    simp only [price,OBlock.Packing.slot,OBlock.Packing.relabel,Pi.toLex_apply,
      Function.comp_apply,fix]
  have less : price K (p.relabel f sf) a t < price K (p.relabel f sf) a d :=
    (p.relabel f sf).slot_strict _ lt
  have ready : Earlier i (price K (p.relabel g step.mono) a t) i (price K (p.relabel f sf) a d) :=
    .inr ⟨rfl,eq.trans_lt less⟩
  obtain ⟨e,v,h⟩ := allocate_template strong control step (tag K p a t)
    ready (legal (p.relabel g step.mono) a t).1 m
  refine ⟨g,e,v,step,bd c,fix,?_⟩
  rw [← eq]
  exact h

#print axioms reenter
#print axioms enter
#print axioms preserve
#print axioms descend
end OmegaY.PTO.Gap.Dynamic
