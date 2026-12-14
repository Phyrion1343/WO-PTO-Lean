import OneYTruth.Gap.AuxTheory

/-! The three-sorted free-variable lemma, with one common proof
for all the expanded comprehension and bounding instances. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
variable {K r m : ℕ} {N R O : Type}

structure Match (v w : Val N R O) (P : Kind → ℕ → Prop) : Prop where
  num : ∀ i, P .num i → v.num i = w.num i
  real : ∀ i, P .set i → v.real i = w.real i
  ord : ∀ i, P .ord i → v.ord i = w.ord i

variable {v w : Val N R O} {P Q : Kind → ℕ → Prop}
theorem Match.mono (h : Match v w P) (l : ∀ s i, Q s i → P s i) : Match v w Q :=
  ⟨fun _ p => h.num _ (l _ _ p),fun _ p => h.real _ (l _ _ p),
    fun _ p => h.ord _ (l _ _ p)⟩

theorem Match.atom (B : Frame K r m N R O) (a : Atom K r m)
    (h : Match v w (fun s i => a.used s i)) : B.atom v a ↔ B.atom w a := by
  cases a with
  | bot => rfl
  | numEq i j | test _ i j =>
    rw [Frame.atom,Frame.atom,h.num i ⟨rfl,.inl rfl⟩,h.num j ⟨rfl,.inr rfl⟩]
  | below i j | same i j =>
    rw [Frame.atom,Frame.atom,h.ord i ⟨rfl,.inl rfl⟩,h.ord j ⟨rfl,.inr rfl⟩]
  | mem i j =>
    rw [Frame.atom,Frame.atom,h.num i (.inl ⟨rfl,rfl⟩),h.real j (.inr ⟨rfl,rfl⟩)]
  | legal u =>
    have e : v.ord ∘ u = w.ord ∘ u := funext fun i => h.ord _ ⟨rfl,i,rfl⟩
    rw [Frame.atom,Frame.atom,e]
  | past u t =>
    have e : v.ord ∘ u = w.ord ∘ u := funext fun i => h.ord _ ⟨rfl,i,.inl rfl⟩
    have f : v.ord ∘ t = w.ord ∘ t := funext fun i => h.ord _ ⟨rfl,i,.inr rfl⟩
    rw [Frame.atom,Frame.atom,e,f]
  | call j u a =>
    have e : v.ord ∘ u = w.ord ∘ u := funext fun i => h.ord _ (.inl ⟨rfl,i,rfl⟩)
    have f : v.num ∘ a.num = w.num ∘ a.num := funext fun i => h.num _ (.inr (.inl ⟨rfl,i,rfl⟩))
    have g : v.real ∘ a.real = w.real ∘ a.real :=
      funext fun i => h.real _ (.inr (.inr (.inl ⟨rfl,i,rfl⟩)))
    have k : v.ord ∘ a.ord = w.ord ∘ a.ord :=
      funext fun i => h.ord _ (.inr (.inr (.inr ⟨rfl,i,rfl⟩)))
    simp only [Frame.atom,Val.arg,e,f,g,k]

theorem Match.holds (B : Frame K r m N R O) (p : F K r m)
    (h : Match v w (fun s i => p.free s i)) : B.holds v p ↔ B.holds w p := by
  induction p generalizing v w with
  | atom a => exact Match.atom B a h
  | imp p q ih jh =>
    exact imp_congr (ih (h.mono fun _ _ l => .inl l))
      (jh (h.mono fun _ _ l => .inr l))
  | all s i p ih =>
    cases s <;> rw [Frame.holds,Frame.holds] <;> refine forall_congr' fun x => ih ?_
    · refine ⟨fun j d => ?_,fun _ d => h.real _ ⟨by simp,d⟩,fun _ d => h.ord _ ⟨by simp,d⟩⟩
      by_cases l : j = i
      · simp [l]
      simpa [l] using h.num _ ⟨fun _ => l,d⟩
    · refine ⟨fun _ d => h.num _ ⟨by simp,d⟩,fun j d => ?_,fun _ d => h.ord _ ⟨by simp,d⟩⟩
      by_cases l : j = i
      · simp [l]
      simpa [l] using h.real _ ⟨fun _ => l,d⟩
    · refine ⟨fun _ d => h.num _ ⟨by simp,d⟩,fun _ d => h.real _ ⟨by simp,d⟩,fun j d => ?_⟩
      by_cases l : j = i
      · simp [l]
      simpa [l] using h.ord _ ⟨fun _ => l,d⟩

theorem F.fresh_set (B : Frame K r m N R O) (v : Val N R O) {i : ℕ} (x : R)
    {p : F K r m} (h : ¬p.free .set i) :
    B.holds {v with real := update v.real i x} p ↔ B.holds v p :=
  Match.holds _ _ ⟨fun _ _ => rfl,fun j z =>
    update_of_ne (show j ≠ i by rintro rfl; exact h z) _ _,fun _ _ => rfl⟩

theorem F.fresh_ord (B : Frame K r m N R O) (v : Val N R O) {i : ℕ} (x : O)
    {p : F K r m} (h : ¬p.free .ord i) :
    B.holds {v with ord := update v.ord i x} p ↔ B.holds v p :=
  Match.holds _ _ ⟨fun _ _ => rfl,fun _ _ => rfl,fun j z =>
    update_of_ne (show j ≠ i by rintro rfl; exact h z) _ _⟩

#print axioms Match.holds
end OmegaY.PTO.Gap.Aux
