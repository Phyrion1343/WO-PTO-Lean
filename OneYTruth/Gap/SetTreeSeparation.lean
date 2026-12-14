import OneYTruth.Gap.SetTreeCondense

/-!
# Full separation in the constructible class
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

open Skolem Parse
variable {M : Obj A → Prop} {x y r : Obj A}

theorem extend_support (h : Trans a) (l : ∀ z, mem z a → L z) (m : L x) :
    ∃ b, Trans b ∧ (∀ z, mem z b → L z) ∧ mem x b ∧ ∀ z, mem z a → mem z b := by
  obtain ⟨_,t,_,_,s,v⟩ := m
  obtain ⟨b,p⟩ := union (double a t)
  have e (z) : mem z b ↔ mem z a ∨ mem z t := by
    rw [p]
    simp only [mem_double]
    constructor
    · rintro ⟨_,rfl|rfl,k⟩
      · exact .inl k
      exact .inr k
    rintro (k|k)
    · exact ⟨_,.inl rfl,k⟩
    exact ⟨_,.inr rfl,k⟩
  refine ⟨b,?_,fun _ p => ((e _).mp p).elim (l _) s.member,(e _).mpr (.inr v),
    fun _ p => (e _).mpr (.inl p)⟩
  intro z m u n
  rcases (e _).mp m with m|m
  · exact (e _).mpr (.inl (h _ m _ n))
  exact (e _).mpr (.inr (s.trans _ m _ n))

theorem support_params (σ : ℕ → Obj A) (p : ∀ j, L (σ j)) (n : ℕ) :
    ∃ a, Trans a ∧ (∀ z, mem z a → L z) ∧ mem (omega A) a ∧ ∀ j, j < n → mem (σ j) a := by
  induction n with
  | zero =>
    obtain ⟨_,a,_,_,s,k⟩ := omega_L A
    exact ⟨_,s.trans,fun _ m => s.member m,k,fun _ q => (Nat.not_lt_zero _ q).elim⟩
  | succ n ih =>
    obtain ⟨a,h,l,w,k⟩ := ih
    obtain ⟨b,q,u,v,t⟩ := extend_support h l (p n)
    refine ⟨b,q,u,t _ w,?_⟩
    intro j e
    rcases (Nat.lt_succ_iff.mp e).lt_or_eq with m|rfl
    · exact t _ (k _ m)
    exact v

theorem bound_L (h : ∀ z, mem z a → L z) :
    ∃ i b d t, Stage i b d t ∧ ∀ z, mem z a → mem z b := by
  obtain ⟨u,m,c⟩ := trans_bound a
  obtain ⟨s,q⟩ := Property.separate (P := L) class_def u
  have t : Trans s := by
    intro x p y k
    obtain ⟨p,l⟩ := (q _).mp p
    exact (q _).mpr ⟨c _ p _ k,l.down k⟩
  obtain ⟨_,r,b,w,v⟩ := extend_support t (fun _ m => ((q _).mp m).2) (omega_L A)
  obtain ⟨_,_,_,_,k,u,_⟩ := reflection (.eq 0 0) r b w
  exact ⟨_,_,_,_,k,fun z l => u _ (v _ ((q _).mpr ⟨c _ m _ l,h _ l⟩))⟩

theorem separate_L {φ : Formula} (m : Matrix false φ)
    (σ : ℕ → Obj A) (p : ∀ i, L (σ i)) :
    ∃ y, L y ∧ ∀ z, mem z y ↔ mem z (σ 1) ∧ On L (update σ 0 z) φ := by
  let ψ := (bel 0 1).and φ
  have n : Matrix false ψ := .both (.mem _ _) m
  obtain ⟨a,h,l,w,k⟩ := support_params σ p (width ψ)
  have one : 1 < width ψ := BoundedDef.free_lt (p := ψ) (.inl ⟨rfl,.inr rfl⟩)
  obtain ⟨_,b,_,_,s,u,r⟩ := reflection n h l w
  obtain ⟨_,_,_,_,v,_,j⟩ := s.next
  let τ (i) := if i < width ψ then σ i else omega A
  have e (i) : mem (τ i) a := by
    unfold τ
    split
    · next t => exact k i t
    exact w
  let ρ (i) : Inside (V A) b := ⟨_,u _ (e i)⟩
  obtain ⟨g,t,q⟩ := Fixed.comprehension s.truth j (fun x => update ρ 0 x) ρ (by
    intro i _
    by_cases b : i = 0
    · exact .inl fun _ => by simp [b]
    exact .inr fun _ => update_of_ne b _ _) n
  refine ⟨_,v.member t,?_⟩
  have val (z : Inside (V A) b) :
      EdgeCode.Sat (inner (V A) b) ψ (update ρ 0 z) ↔ On (fun x => mem x b) (update τ 0 z.val) ψ := by
    have e : (Subtype.val ∘ update ρ 0 z) = update τ 0 z.val := by
      funext i
      by_cases q : i = 0
      · simp [q]
      simp only [Function.comp_apply,update_of_ne q]; rfl
    rw [←e]
    exact (on_real n (M := fun x => mem x b) _ _).symm
  have ambient (z : Obj A) :
      On L (update τ 0 z) ψ ↔ mem z (σ 1) ∧ On L (update σ 0 z) φ := by
    refine (on_congr n (ρ := update σ 0 z) ?_).trans ?_
    · intro i f
      by_cases q : i = 0
      · simp [q]
      rw [update_of_ne q,update_of_ne q]
      exact if_pos (BoundedDef.free_lt f)
    simp [On,bel,ψ]
  have reflected (z) (p : mem z (σ 1)) :=
    r (update τ 0 z) (by
      intro i
      by_cases t : i = 0
      · rw [t, update_self]; exact h _ (k 1 one) _ p
      rw [update_of_ne t]; exact e i)
  intro z
  refine (q z).trans ?_
  constructor
  · rintro ⟨x,rfl,o⟩
    have g := (val _).mp o
    have p : mem x.val (σ 1) := by
      have t : mem (update τ 0 x.val 0) (update τ 0 x.val 1) := g.1
      simpa [τ,one] using t
    exact (ambient _).mp ((reflected _ p).mpr g)
  intro g
  let x : Inside (V A) b := ⟨_,u _ (h _ (k 1 one) _ g.1)⟩
  exact ⟨x,rfl,(val _).mpr ((reflected _ g.1).mp ((ambient _).mpr g))⟩

theorem separation (A : Arithmetic W D) {φ : Formula} (m : Matrix false φ)
    (σ : ℕ → Subtype (@L _ W D A)) (ζ : ℕ → Subtype (@L _ W D A) → Prop) :
    ∃ y, ∀ z, Mem (Restrict L) z y ↔ Mem (Restrict L) z (σ 1) ∧
      φ.Real (Restrict L) (fun _ => True) (update σ 0 z) ζ := by
  obtain ⟨y,l,k⟩ := separate_L m (Subtype.val ∘ σ) (fun _ => (σ _).property)
  refine ⟨⟨y,l⟩,fun z => (k z.val).trans (and_congr Iff.rfl ?_)⟩
  refine Iff.trans ?_ (on_real m (update σ 0 z) ζ)
  apply on_congr m
  intro i _
  by_cases e : i = 0 <;> simp [e]

#print axioms bound_L
#print axioms separation

end Build

end OmegaY.PTO.Gap.SetTree
