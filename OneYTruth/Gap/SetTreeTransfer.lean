import OneYTruth.Gap.SetTreeHull

/-!
# Reflection of a fixed membership formula along a class collapse

Each existential subformula generates one definable request, with a
finite tuple of parameters packed by iterated pairing.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

namespace Skolem

variable {M : Obj A → Prop} {x y r : Obj A} {φ ψ : Formula}

def On (M : Obj A → Prop) (σ : ℕ → Obj A) : Formula → Prop
  | .eq x y => σ x = σ y
  | .rel _ x y => mem (σ x) (σ y)
  | .neg p => ¬ On M σ p
  | .and p q => On M σ p ∧ On M σ q
  | .ex x p => ∃ a, M a ∧ On M (update σ x a) p
  | _ => False

theorem on_real (m : Matrix false φ) (σ : ℕ → Subtype M)
    (ζ : ℕ → Subtype M → Prop) :
    On M (Subtype.val ∘ σ) φ ↔ φ.Real (Restrict M) (fun _ => True) σ ζ := by
  have e (σ : ℕ → Subtype M) (i : ℕ) (y : Subtype M) :
      update (Subtype.val ∘ σ) i y.val = Subtype.val ∘ update σ i y := by
    funext j
    by_cases l : j = i <;> simp [l]
  induction m generalizing σ with
  | eq i j => exact Subtype.val_inj
  | mem i j => exact Iff.rfl
  | neg _ ih => exact not_congr (ih σ)
  | both _ _ ih jh => exact and_congr (ih σ) (jh σ)
  | exists' i _ _ ih =>
    simp only [On,Real]
    constructor
    · rintro ⟨a,l,k⟩
      let y : Subtype M := ⟨a,l⟩
      exact ⟨y,(ih _).mp (e σ i y ▸ k)⟩
    rintro ⟨a,k⟩
    exact ⟨_,a.property,(e σ i a).symm ▸ (ih _).mpr k⟩
  | bd i j ne _ ih =>
    simp only [bounded,bel,On,Real,update_self,update_of_ne ne.symm,comp_apply]
    constructor
    · rintro ⟨a,l,h,k⟩
      let y : Subtype M := ⟨a,l⟩
      exact ⟨y,h,(ih _).mp (e σ i y ▸ k)⟩
    rintro ⟨a,h,k⟩
    exact ⟨_,a.property,h,(e σ i a).symm ▸ (ih _).mpr k⟩

theorem on_def (d : Property M) (m : Matrix false φ)
    {σ : X → ℕ → Obj A} (e : ∀ i, Expr Γ (fun x => σ x i)) :
    Def A Γ (fun x => On M (σ x) φ) := by
  induction m generalizing X with
  | eq i j => exact (e i).eq (e j)
  | mem i j => exact (e i).mem (e j)
  | neg _ ih => exact (ih e).neg
  | both _ _ ih jh => exact (ih e).and (jh e)
  | exists' i _ _ ih =>
    refine exObj ?_
    intro Y Δ π k q v
    refine (d v.expr).and (ih (σ := fun y => update (σ (π y)) i (elem (q y))) ?_)
    intro j
    by_cases t : j = i
    · simp only [t,update_self]; exact v.expr
    simp only [update_of_ne t]; exact (e j).comp k
  | bd i j ne _ ih =>
    simp only [bounded,bel,On,update_self,update_of_ne ne.symm]
    refine exObj ?_
    intro Y Δ π k q v
    refine (d v.expr).and ((v.expr.mem ((e j).comp k)).and
      (ih (σ := fun y => update (σ (π y)) i (elem (q y))) ?_))
    intro l
    by_cases t : l = i
    · simp only [t,update_self]; exact v.expr
    simp only [update_of_ne t]; exact (e l).comp k

theorem on_congr (m : Matrix false φ) {σ ρ : ℕ → Obj A}
    (e : ∀ i, φ.free false i → σ i = ρ i) : On M σ φ ↔ On M ρ φ := by
  induction m generalizing σ ρ with
  | eq i j =>
    simp only [On,e _ ⟨rfl,.inl rfl⟩,e _ ⟨rfl,.inr rfl⟩]
  | mem i j =>
    simp only [bel,On,e _ ⟨rfl,.inl rfl⟩,e _ ⟨rfl,.inr rfl⟩]
  | neg _ ih => exact not_congr (ih e)
  | both _ _ ih jh => exact and_congr (ih fun _ h => e _ (.inl h)) (jh fun _ h => e _ (.inr h))
  | exists' i _ _ ih =>
    refine exists_congr fun y => and_congr Iff.rfl (ih ?_)
    intro j h
    by_cases t : j = i
    · simp [t]
    rw [update_of_ne t,update_of_ne t]
    exact e j ⟨fun _ => t,h⟩
  | bd i j ne _ ih =>
    simp only [bounded,bel,On,update_self,update_of_ne ne.symm]
    rw [e j ⟨fun _ => ne.symm,.inl ⟨rfl,.inr rfl⟩⟩]
    refine exists_congr fun y => and_congr Iff.rfl (and_congr Iff.rfl (ih ?_))
    intro j h
    by_cases t : j = i
    · simp [t]
    rw [update_of_ne t,update_of_ne t]
    exact e j ⟨fun _ => t,.inr h⟩

noncomputable def pack (σ : ℕ → Obj A) : ℕ → Obj A
  | 0 => tag₀ A
  | k+1 => pair (pack σ k) (σ k)

theorem pack_inj {σ ρ : ℕ → Obj A} {n} (e : pack σ n = pack ρ n) :
    ∀ i, i < n → σ i = ρ i := by
  induction n with
  | zero => exact fun _ t => (Nat.not_lt_zero _ t).elim
  | succ n ih =>
    obtain ⟨h,k⟩ := pair_split e
    intro i l
    rcases (Nat.lt_succ_iff.mp l).lt_or_eq with q|rfl
    · exact ih h _ q
    exact k

theorem Seed.pack (s : Seed M) {σ : ℕ → Obj A} (m : ∀ i, M (σ i)) (k : ℕ) :
    M (Skolem.pack σ k) := by
  induction k with
  | zero => exact s.numbers _
  | succ _ h => exact s.pair h (m _)

theorem ex_pack {P : X → (ℕ → Obj A) → Prop} (n : ℕ)
    {σ : X → ℕ → Obj A} (e : ∀ j, Expr Γ (fun x => σ x j))
    (d : ∀ {Y : Type} {Δ : Ctx D Y} (π : Y → X), Map Δ Γ π →
      ∀ ρ : Y → ℕ → Obj A, (∀ j, Expr Δ (fun y => ρ y j)) →
        Def A Δ (fun y => P (π y) (ρ y))) :
    Def A Γ (fun x => ∃ ρ, (∀ j, n ≤ j → ρ j = σ x j) ∧ P x ρ) := by
  induction n generalizing X with
  | zero =>
    refine (d id ⟨fun h => h,fun h => h⟩ σ e).congr ?_
    intro x
    refine ⟨fun h => ⟨σ x,fun _ _ => rfl,h⟩,?_⟩
    rintro ⟨ρ,a,b⟩
    exact (show ρ = σ x from funext fun j => a _ (Nat.zero_le _)) ▸ b
  | succ n ih =>
    have m : Def A Γ (fun x => ∃ v, ∃ ρ, (∀ j, n ≤ j → ρ j = update (σ x) n v j) ∧ P x ρ) := by
      refine exObj ?_
      intro Y Δ π l v h
      refine ih (P := fun y => P (π y)) (σ := fun y => update (σ (π y)) n (elem (v y))) ?_
        (fun _ t => d _ (l.trans t))
      intro j
      by_cases k : j = n
      · simp only [k,update_self]; exact h.expr
      simp only [update_of_ne k]; exact (e j).comp l
    refine m.congr ?_
    intro x
    constructor
    · rintro ⟨v,ρ,u,q⟩
      exact ⟨ρ,fun j h => (u j (by omega)).trans (update_of_ne (by omega) _ _),q⟩
    rintro ⟨ρ,u,q⟩
    refine ⟨ρ n,ρ,?_,q⟩
    intro j h
    by_cases t : j = n
    · simp [t]
    rw [update_of_ne t]; exact u _ (by omega)

theorem pack_def {σ : X → ℕ → Obj A} (e : ∀ j, Expr Γ (fun x => σ x j)) (n : ℕ) :
    Expr Γ (fun x => pack (σ x) n) := by
  induction n with
  | zero => exact Expr.const _ _
  | succ n ih => exact ih.pair (e _)

theorem stable_witness (A : Arithmetic W D) (i₀ : ℕ) (m : Matrix false φ) :
    Stable (fun M : Obj A → Prop => ∀ (σ : ℕ → Obj A), (∀ i, M (σ i)) →
      (∃ y, L y ∧ On L (update σ i₀ y) φ) →
      ∃ y, M y ∧ On L (update σ i₀ y) φ) := by
  let n := width φ
  let R (i y : Obj A) := ∃ σ, (∀ j, n ≤ j → σ j = tag₀ A) ∧
    pack σ n = i ∧ On L (update σ i₀ y) φ
  have f : Relation R := by
    intro X Γ i y p q
    refine ex_pack n (σ := fun _ _ => tag₀ A) (fun _ => Expr.const _ _) ?_
    intro Y Δ π k σ e
    refine ((pack_def e n).eq (p.comp k)).and
      (on_def class_def m (σ := fun x => update (σ x) i₀ (y (π x))) ?_)
    intro j
    by_cases l : j = i₀
    · simp only [l,update_self]; exact q.comp k
    simp only [update_of_ne l]; exact e _
  refine ⟨R,f,?_⟩
  rintro M s r σ h ⟨y,l,p⟩
  let σ' := fun j => if j < n then σ j else tag₀ A
  have k (j) : M (σ' j) := by
    unfold σ'
    split
    · exact h _
    exact s.numbers _
  have e {ρ} (q : pack ρ n = pack σ' n) (z) :
      On L (update ρ i₀ z) φ ↔ On L (update σ i₀ z) φ := by
    apply on_congr m
    intro j t
    by_cases v : j = i₀
    · simp [v]
    have w := BoundedDef.free_lt t
    rw [update_of_ne v,update_of_ne v]
    exact (pack_inj q j w).trans (if_pos w)
  obtain ⟨u,a,ρ,_,b,c⟩ := r _ (s.pack k n)
    ⟨y,l,σ',fun _ m => if_neg (Nat.not_lt.mpr m),rfl,(e rfl _).mpr p⟩
  exact ⟨_,a,(e b _).mp c⟩


def Reflects (M : Obj A → Prop) (φ : Formula) :=
  ∀ b, ∀ C : Collapse M b, Extensional M → ∀ σ ρ, (∀ i, C.map (σ i) (ρ i)) →
    (On L σ φ ↔ On (fun x => mem x b) ρ φ)

theorem stable_ex (A : Arithmetic W D) (i : ℕ) (m : Matrix false φ)
    (r : Stable (fun M : Obj A → Prop => Reflects M φ)) :
    Stable (fun M : Obj A → Prop => Reflects M (.ex i φ)) := by
  refine ((stable_witness A i m).and r).imp ?_
  intro M s p b C h σ ρ e
  have t (x y) (u : C.map x y) := p.2 b C h (update σ i x) (update ρ i y) (by
    intro j
    by_cases l : j = i
    · simp only [l,update_self]; exact u
    simp only [update_of_ne l]; exact e _)
  constructor
  · intro v
    obtain ⟨x,k,a⟩ := p.1 σ (fun i => C.left (e i)) v
    obtain ⟨y,u⟩ := (C.domain _).mp k
    exact ⟨_,C.right u,(t _ _ u).mp a⟩
  rintro ⟨y,k,a⟩
  obtain ⟨x,u⟩ := (C.range _).mp k
  exact ⟨_,s.sub (C.left u),(t _ _ u).mpr a⟩

theorem stable_mem (A : Arithmetic W D) (i j : ℕ) :
    Stable (fun M : Obj A → Prop => Reflects M (bel i j)) := by
  refine Stable.base ?_
  intro M _ b C h σ ρ k
  exact C.member h (k _) (k _)

theorem stable_and {φ ψ : Formula} (A : Arithmetic W D)
    (p : Stable (fun M : Obj A → Prop => Reflects M φ))
    (q : Stable (fun M : Obj A → Prop => Reflects M ψ)) :
    Stable (fun M : Obj A → Prop => Reflects M (.and φ ψ)) := by
  refine (p.and q).imp ?_
  intro M _ r b C h σ ρ k
  exact and_congr (r.1 _ C h _ _ k) (r.2 _ C h _ _ k)

theorem stable_reflect (A : Arithmetic W D) (m : Matrix false φ) :
    Stable (fun M : Obj A → Prop => Reflects M φ) := by
  induction m with
  | eq i j =>
    refine Stable.base ?_
    intro M _ b C h σ ρ k
    change σ i = σ j ↔ ρ i = ρ j
    exact ⟨fun e => C.unique (k _) (e.symm ▸ k j),fun e => C.reflected h _ _ _ (k _) (e.symm ▸ k j)⟩
  | mem i j => exact stable_mem _ _ _
  | neg _ ih =>
    refine ih.imp ?_
    intro M _ r b C h σ ρ k
    exact not_congr (r _ C h _ _ k)
  | both _ _ ih jh => exact stable_and _ ih jh
  | exists' i _ q ih => exact stable_ex _ i q ih
  | bd i j _ q ih => exact stable_ex _ i (.both (.mem i j) q) (stable_and _ (stable_mem _ i j) ih)

#print axioms stable_reflect

end Skolem

end Build

end OmegaY.PTO.Gap.SetTree
