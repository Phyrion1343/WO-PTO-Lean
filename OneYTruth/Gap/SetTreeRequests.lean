import OneYTruth.Gap.SetTreeHCModel

/-!
# Internal Skolem requests

Matrices give requests definable with parameters over the
constructible class. The chosen operation can be applied within
a finite code, so the resulting hull has an internal enumeration.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem
variable {Γ : Set (X → Obj A)} {Δ : Set (Y → Obj A)} {Θ : Set (Z → Obj A)}
  {f g k l : X → Obj A} {P Q : X → Prop} {π : Y → X} {ρ : Z → Y} {a b : Obj A}


namespace Requests
variable {M : Obj A → Prop} {R S : Obj A → Obj A → Prop}
  {P Q : (Obj A → Prop) → Prop} {x y r : Obj A} {φ ψ : Formula}

def Stable (P : (Obj A → Prop) → Prop) :=
  ∃ R : Obj A → Obj A → Prop, Binary R ∧ ∀ M, Seed M → Replies M R → P M

theorem Stable.base (u : ∀ M, Seed M → P M) : Stable P :=
  ⟨fun _ _ => False,fun a _ => (Def.eq a a).neg.congr fun _ => by simp,fun _ h _ => u _ h⟩

theorem Stable.request (r : Binary R) : Stable (fun M => Replies M R) :=
  ⟨_,r,fun _ _ e => e⟩

theorem Stable.imp (d : Stable P) (f : ∀ M, Seed M → P M → Q M) : Stable Q := by
  obtain ⟨r,h,k⟩ := d
  exact ⟨_,h,fun _ s m => f _ s (k _ s m)⟩


theorem tagged (b : L x) (r : Binary R) :
    Binary (fun i y => ∃ z, i = pair x z ∧ R z y) := by
  intro X Γ i y h k
  have d : Def Γ (fun t => ∃ z, L z ∧ i t = pair x z ∧ R z (y t)) := by
    refine exL ?_
    intro Y Δ π m z u
    exact (Def.pair (h.comp m) (.const b) u).and (r u (k.comp m))
  exact d.congr fun t => exists_congr fun _ =>
    and_iff_right_of_imp fun e => (unpair (e.1 ▸ h.inside t)).2

theorem either_def (r : Binary R) (s : Binary S) : Binary (Either R S) :=
  fun i y => (tagged (num_L _ _) r i y).or (tagged (num_L _ _) s i y)

theorem Stable.and (p : Stable P) (q : Stable Q) : Stable (fun M => P M ∧ Q M) := by
  obtain ⟨r,h,k⟩ := p
  obtain ⟨s,l,t⟩ := q
  exact ⟨_,either_def h l,fun _ u w => ⟨k _ u (Skolem.first u w),t _ u (second u w)⟩⟩

theorem stable_pair {P : Obj A → Obj A → Obj A → Prop}
    (d : ∀ {X : Type} {Γ : Set (X → Obj A)} {x y z : X → Obj A}, Term Γ x → Term Γ y → Term Γ z →
      Def Γ (fun u => P (x u) (y u) (z u))) :
    Stable (fun M => ∀ x y, M x → M y → (∃ z, L z ∧ P x y z) → ∃ z, M z ∧ P x y z) := by
  let R (p z : Obj A) := ∃ x y, p = pair x y ∧ P x y z
  have k : Binary R := by
    intro X Γ p z h l
    refine exPair h ?_
    intro Y Δ π m x y t u
    exact d t u (l.comp m)
  refine ⟨R,k,?_⟩
  rintro M s r x y a b ⟨z,h,p⟩
  obtain ⟨z,k,u,v,e,q⟩ := r _ (s.pair a b) ⟨z,h,x,y,rfl,p⟩
  obtain ⟨rfl,rfl⟩ := pair_split e
  exact ⟨z,k,q⟩

theorem stable_extensional (A : Arithmetic W D) : Stable (@Extensional _ W D A) := by
  have d := stable_pair (P := fun x y z : Obj A => ¬(mem z x ↔ mem z y))
    (fun h k u => ((Def.mem u h).iff (Def.mem u k)).neg)
  refine d.imp ?_
  intro M s r x y a b p
  apply ext
  intro z
  by_contra h
  have l : L z := by
    by_cases e : mem z x
    · exact (s.sub a).down e
    exact (s.sub b).down (Classical.byContradiction fun f => h (iff_of_false e f))
  obtain ⟨z,m,n⟩ := r _ _ a b ⟨z,l,h⟩
  exact n (p _ m)

theorem stable_saturated (A : Arithmetic W D) : Stable (@Saturated _ W D A) := by
  have m := stable_pair (P := @Adjoin _ W D A) (fun h k u => Def.adjoin h k u)
  have n := stable_pair (P := @Union _ (V A)) (by
    intro X Γ x y z p q h
    refine Def.ext (S := fun x' u => mem u (x x') ∨ mem u (y x')) h
      (fun x _ e => e.elim (p.inside x).down (q.inside x).down) ?_
    intro Y Δ π t a b
    exact (Def.mem b (p.comp t)).or (Def.mem b (q.comp t)))
  refine (m.and n).imp ?_
  intro M s h
  constructor
  · intro x y a b
    obtain ⟨z,k⟩ := adjoin x y
    exact h.1 _ _ a b ⟨_,(s.sub a).add (s.sub b) k,k⟩
  intro x y a b
  exact h.2 _ _ a b ((core_L A).join (s.sub a) (s.sub b))


theorem ex_pack {P : X → (ℕ → Obj A) → Prop} (n : ℕ)
    {σ : X → ℕ → Obj A} (e : ∀ j, Term Γ (fun x => σ x j))
    (d : ∀ {Y : Type} {Δ : Set (Y → Obj A)} (π : Y → X), Map Δ Γ π →
      ∀ ρ : Y → ℕ → Obj A, (∀ j, Term Δ (fun y => ρ y j)) →
        Def Δ (fun y => P (π y) (ρ y))) :
    Def Γ (fun x => ∃ ρ, (∀ j, n ≤ j → ρ j = σ x j) ∧ (∀ j, L (ρ j)) ∧ P x ρ) := by
  induction n generalizing X with
  | zero =>
    refine (d id (fun {_} h => h) σ e).congr ?_
    intro x
    refine ⟨fun h => ⟨σ x,fun _ _ => rfl,fun j => (e j).inside x,h⟩,?_⟩
    rintro ⟨ρ,a,_,b⟩
    exact (show ρ = σ x from funext fun j => a _ (Nat.zero_le _)) ▸ b
  | succ n ih =>
    have m : Def Γ (fun x => ∃ v, L v ∧ ∃ ρ, (∀ j, n ≤ j → ρ j = update (σ x) n v j) ∧
        (∀ j, L (ρ j)) ∧ P x ρ) := by
      refine exL ?_
      intro Y Δ π l v h
      refine ih (P := fun y => P (π y)) (σ := fun y => update (σ (π y)) n (v y)) ?_
        (fun _ t => d _ (l.trans t))
      intro j
      by_cases k : j = n
      · simp only [k,update_self]; exact h
      simp only [update_of_ne k]; exact (e j).comp l
    refine m.congr ?_
    intro x
    constructor
    · rintro ⟨v,_,ρ,u,q⟩
      exact ⟨ρ,fun j h => (u j (by omega)).trans (update_of_ne (by omega) _ _),q⟩
    rintro ⟨ρ,u,a,q⟩
    refine ⟨ρ n,a n,ρ,?_,a,q⟩
    intro j h
    by_cases t : j = n
    · simp [t]
    rw [update_of_ne t]; exact u _ (by omega)

theorem pack_def {σ : X → ℕ → Obj A} (e : ∀ j, Term Γ (fun x => σ x j)) (n : ℕ)
    (h : Term Γ f) : Def Γ (fun x => pack (σ x) n = f x) := by
  induction n generalizing X with
  | zero => exact Def.eq (.const (num_L _ _)) h
  | succ n ih =>
    have d : Def Γ (fun x => ∃ p, L p ∧ pack (σ x) n = p ∧ f x = pair p (σ x n)) := by
      refine exL ?_
      intro Y Δ π m p u
      exact (ih (σ := σ ∘ π) (fun j => (e j).comp m) u).and (Def.pair (h.comp m) u ((e n).comp m))
    refine d.congr fun x => ⟨fun ⟨_,_,k,t⟩ => by rw [Skolem.pack,k,t],?_⟩
    intro p
    have l := unpair (show L (pack (σ x) (n+1)) from p.symm ▸ h.inside x)
    exact ⟨_,l.1,rfl,p.symm⟩

theorem stable_witness (A : Arithmetic W D) (i₀ : ℕ) (m : Matrix false φ) :
    Stable (fun M : Obj A → Prop => ∀ (σ : ℕ → Obj A), (∀ i, M (σ i)) →
      (∃ y, L y ∧ On L (update σ i₀ y) φ) →
      ∃ y, M y ∧ On L (update σ i₀ y) φ) := by
  let n := width φ
  let R (i y : Obj A) := ∃ σ, (∀ j, n ≤ j → σ j = tag₀ A) ∧ (∀ j,L (σ j)) ∧
    pack σ n = i ∧ On L (update σ i₀ y) φ
  have f : Binary R := by
    intro X Γ i y p q
    refine ex_pack n (σ := fun _ _ => tag₀ A) (fun _ => Term.const (num_L _ _)) ?_
    intro Y Δ π k σ e
    refine (pack_def e n (p.comp k)).and
      ⟨φ,m,fun j x => update (σ x) i₀ (y (π x)) j,?_,fun _ => Iff.rfl⟩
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
  obtain ⟨u,a,ρ,_,_,b,c⟩ := r _ (s.pack k n)
    ⟨y,l,σ',fun _ m => if_neg (Nat.not_lt.mpr m),fun j => s.sub (k j),rfl,(e rfl _).mpr p⟩
  exact ⟨_,a,(e b _).mp c⟩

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


end Requests

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
