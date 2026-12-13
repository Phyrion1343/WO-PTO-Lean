import OneYTruth.OmegaPTO.Bands
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A band need not be transitive. Preserve the finite supports of all
relevant paths at once, including the intermediate vertices. -/
namespace OmegaY.PTO.Zero
open Relation
open scoped Classical
variable {X : Type} [LinearOrder X] {r i j n : Nat} {W : Bands 0 r X}
    {x y u z : X}

abbrev Edge (W : Bands 0 r X) (j : Nat) := W.R j (high 0 X)
abbrev Trail (W : Bands 0 r X) (j : Nat) := TransGen (Edge W j)

theorem limits (p : Trail W j x y) : j < r ∧ x < y := by
  induction p with
  | single a => exact ⟨(W.valid a).1,(W.valid a).2.2⟩
  | tail _ a ih => exact ⟨ih.1, ih.2.trans (W.valid a).2.2⟩

def Transfers (W : Bands 0 r X) (u : X) (S : Set X) (φ : X → X) (i : Nat) :=
  ∀ ⦃j a b⦄, a ∈ S → (b ∈ S ∨ b = u ∧ j < i) → Edge W j a b → Edge W j (φ a) (φ b)

theorem Transfers.sub {A B : Set X} {φ : X → X} (p : Transfers W u B φ i) (h : A ⊆ B) :
    Transfers W u A φ i := fun _ _ _ a b => p (h a) (b.imp_left (fun k => h k))

theorem support (p : Trail W j x y) (b : y < u ∨ y = u ∧ j < i) :
    ∃ S : Set X, S.Finite ∧ (∀ a ∈ S, a < u) ∧
      ∀ φ, Transfers W u S φ i → Trail W j (φ x) (φ y) := by
  induction p with
  | @single y a =>
    have xy := (W.valid a).2.2
    have xu := xy.trans_le (b.elim le_of_lt (fun h => h.1.le))
    rcases b with l|e
    · refine ⟨{x,y},(Set.finite_singleton y).insert x,?_,fun φ tr => .single (tr (.inl rfl) (.inl (.inr rfl)) a)⟩
      rintro t (rfl|rfl)
      · exact xu
      · exact l
    · exact ⟨{x},Set.finite_singleton _,by simpa using xu,fun φ tr => .single (tr rfl (.inr e) a)⟩
  | @tail z y p a ih =>
    have zy := (W.valid a).2.2
    have zu := zy.trans_le (b.elim le_of_lt (fun h => h.1.le))
    obtain ⟨S,fin,bd,ok⟩ := ih (.inl zu)
    rcases b with l|e
    · refine ⟨insert z (insert y S),(fin.insert _).insert _,?_,?_⟩
      · rintro t (rfl|rfl|k)
        · exact zu
        · exact l
        · exact bd _ k
      exact fun φ tr => .tail (ok φ (tr.sub fun _ h => .inr (.inr h)))
        (tr (.inl rfl) (.inl (.inr (.inl rfl))) a)
    · refine ⟨insert z S,fin.insert _,?_,?_⟩
      · rintro t (rfl|k)
        · exact zu
        · exact bd _ k
      exact fun φ tr => .tail (ok φ (tr.sub fun _ h => .inr h)) (tr (.inl rfl) (.inr e) a)

def Allowed (W : Bands 0 r X) (i : Nat) (u x y : X) (j : Nat) :=
  Trail W j x y ∧ (y < u ∨ y = u ∧ j < i)

theorem supports {f : Fin n → X} (bd : ∀ a, f a < u) (zu : z < u) (W : Bands 0 r X) (i : Nat) :
    ∃ S : Set X, S.Finite ∧ (∀ a ∈ S, a < u) ∧ z ∈ S ∧ (∀ a, f a ∈ S) ∧
      ∀ φ, Transfers W u S φ i →
        (∀ j a b, Trail W j (f a) (f b) → Trail W j (φ (f a)) (φ (f b))) ∧
        (∀ j a, j < i → Trail W j (f a) u → Trail W j (φ (f a)) (φ u)) := by
  let I := Fin n × Option (Fin n) × Fin r
  let Y (a : I) : X := a.2.1.elim u f
  have aux (a : I) : ∃ S : Set X, S.Finite ∧ (∀ t ∈ S, t < u) ∧
      ∀ φ, Transfers W u S φ i → Allowed W i u (f a.1) (Y a) a.2.2.val →
      Trail W a.2.2.val (φ (f a.1)) (φ (Y a)) := by
    by_cases h : Allowed W i u (f a.1) (Y a) a.2.2.val
    · obtain ⟨S,fin,l,e⟩ := support h.1 h.2
      exact ⟨_,fin,l,fun φ t _ => e φ t⟩
    · exact ⟨∅,Set.finite_empty,by simp,fun _ _ k => (h k).elim⟩
  choose s fin h e using aux
  let S := insert z (Set.range f ∪ ⋃ a, s a)
  refine ⟨S,((Set.finite_range f).union (Set.finite_iUnion fin)).insert _,?_,.inl rfl,
    fun a => .inr (.inl ⟨a,rfl⟩),?_⟩
  · rintro t (rfl|⟨a,rfl⟩|l)
    · exact zu
    · exact bd _
    obtain ⟨a,k⟩ := Set.mem_iUnion.mp l
    exact h a t k
  intro φ tr
  have sub (a : I) := tr.sub (show s a ⊆ S from
    fun _ k => .inr (.inr (Set.mem_iUnion.mpr ⟨a,k⟩)))
  constructor
  · intro j a b p
    exact e (a,some b,⟨j,(limits p).1⟩) φ (sub _) ⟨p,.inl (bd b)⟩
  · intro j a l p
    exact e (a,none,⟨j,(limits p).1⟩) φ (sub _) ⟨p,.inr ⟨rfl,l⟩⟩

end OmegaY.PTO.Zero
#print axioms OmegaY.PTO.Zero.supports
