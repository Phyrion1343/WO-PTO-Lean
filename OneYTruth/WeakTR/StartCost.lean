import OneYTruth.WeakTR.Numerals

/-! Issue the initial diagram for an arbitrary fixed standard width. All charges must strictly precede their senders. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u v w : X → R} {n o : X → N}

namespace Local
open Spacing (IsOrd)
variable {Φ : Clause A} {D L : Class₂ A} {g h : Obj A}

namespace Diagram
variable {H E : X → Class₂ A} {v₁ v₂ v₃ v₄ : X → Obj A} {c u k w e : Obj A}

variable {F G : Obj A → Obj A} {T I : Obj A → Obj A → Obj A → Prop}

variable {P₀ P₁ : Obj A → Obj A} {v₀ : Obj A}

omit [Nonempty N] [Nonempty R] in
theorem collect_slots (A : Numbers B) (f : ℕ → Obj A) (n : ℕ) :
    ∃ F, MapDef F ∧ ∀ i, i ≤ n → F (slot A i) = f i := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => f 0,?_,fun i t => by rw [show i = 0 by omega]⟩
    intro X Γ p q _ v
    exact Defined.arithmetic s ((Expr.const _ (f 0)).eq v)
  | succ n ih =>
    obtain ⟨F,h,l⟩ := ih
    let G x := if mem x (slot A (n+1)) then F x else f (n+1)
    have b : MapDef G := by
      intro X Γ p q u v
      have d : Defined B Γ (fun i => mem (p i) (slot A (n+1))) :=
        Defined.arithmetic s (u.mem (.const _ (slot A (n+1))))
      refine ((d.and (h u v)).or (d.neg.and
        (Defined.arithmetic s ((Expr.const _ (f (n+1))).eq v)))).congr ?_
      intro i
      by_cases z : mem (p i) (slot A (n+1)) <;> simp only [G,z,if_true,if_false,
        true_and,not_true_eq_false,false_and,or_false,false_or,not_false_eq_true]
    refine ⟨G,b,?_⟩
    intro i k
    unfold G
    rw [slot_lt]
    rcases k.eq_or_lt with rfl|t
    · rw [if_neg (lt_irrefl _)]
    rw [if_pos t,l i (by omega)]

theorem strict_draw (A : Numbers B) {T : Obj A → Obj A → Obj A → Prop} (n : ℕ) (o : Trace T (slot A n))
    (m : ∀ i x y, T i x y → mem i x) : ∃ w, Witness s T (slot A n) w := by
  obtain ⟨f,_,ord,inc,t⟩ := initial s (omega_ord A) n
  obtain ⟨F,p,g⟩ := collect_slots s A f n
  refine ⟨_,F,⟨⟨p,by rw [g n le_rfl]; exact ord _ le_rfl,?_⟩,?_⟩,rfl⟩
  · intro x y a b
    obtain ⟨j,h,rfl⟩ := index_of_slot A b
    obtain ⟨i,k,rfl⟩ := (below_slot A j _).mp a
    rw [g _ (by omega),g _ h]
    exact inc _ _ k h
  intro i x y a
  obtain ⟨_,xy,yu⟩ := o _ _ _ a
  obtain ⟨k,h,rfl⟩ := index_of_slot A yu
  obtain ⟨j,l,rfl⟩ := (below_slot A k _).mp xy
  obtain ⟨i,b,rfl⟩ := (below_slot A j _).mp (m _ _ _ a)
  rw [g _ (by omega),g _ (by omega),g _ h]
  exact t _ _ _ b l h _ (.inr rfl)

theorem start (n : ℕ) (o : Trace (arcs e) (slot A n))
    (m : ∀ i x y, arcs e i x y → mem i x) :
    ∃ w, Cert s e (slot A n) w := by
  obtain ⟨w,d⟩ := strict_draw s A n o m
  exact ⟨w,d.cert s ⟨numeral_ord _ _,o⟩⟩

#print axioms start
end Diagram
end Local
end Countable
end Inner

end OneY.WeakTR.Source
