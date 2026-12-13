import OneYTruth.OmegaPTO.TableProgram

/-! Reachability in the MAX calculus, with the exact embedding of the
old points carried along the finite history. -/
namespace OmegaY.PTO
open Keys Table

inductive Table.Travel (r : Nat) {K : Nat} :
    Nat → Table K → Nat → Table K → (Nat → Nat) → Prop
  | refl {n : Nat} {M : Table K} : Table.Travel r n M n M id
  | step {n c u k : Nat} {H : Word K} {M : Table K} : Payment r n M c u k H →
      Table.Travel r n M (n+(u-c)) (fire M c u k H) (old c u)
  | trans {n m l : Nat} {M N L : Table K} {e f : Nat → Nat} :
      Table.Travel r n M m N e → Table.Travel r m N l L f → Table.Travel r n M l L (f ∘ e)

namespace Table.Travel
variable {K r n m l : Nat} {M N : Table K} {e : Nat → Nat}

theorem strict (t : Travel r n M m N e) : StrictMono e := by
  induction t with
  | refl => exact strictMono_id
  | step => exact old_strict _ _
  | trans _ _ a b => exact b.comp a

theorem bound (t : Travel r n M m N e) : ∀ x, x < n → e x < m := by
  induction t with
  | refl => exact fun _ h => h
  | step h =>
    have un := h.un
    intro x xn
    unfold old
    split <;> omega
  | trans _ _ a b => exact fun x l => b _ (a x l)

theorem valid (t : Travel r n M m N e) : Valid r n M → Valid r m N := by
  induction t with
  | refl => exact id
  | step h => exact fun _ => h.fired
  | trans _ _ a b => exact b ∘ a

end Table.Travel

namespace Positive.Program
variable {K r : Nat} {p : Program K r}

structure Address {X : Type} (p : Program K r) (R : X → X → Prop) (E : X) where
  born : X → Nat
  pos : Nat → X → Nat
  bound : ∀ {m x}, born x ≤ m → pos m x < (p.graph m).n
  order : ∀ {m x y}, born x ≤ m → born y ≤ m → R x y → pos m x < pos m y
  stable : ∀ {m x}, born x ≤ m →
    pos (m+1) x = old (p.cut m) (p.target m) (pos m x)
  top : born E = 0
  init : pos 0 E = 1
  last : ∀ x, x = E ∨ R x E

namespace Play
variable {X : Type} {R : X → X → Prop} {E : X}
variable (z : p.Play) (d : p.Address R E)

def embed (m : Nat) (x : X) := (z.scene m).p.A (d.pos m x)

theorem bound {x : X} {m : Nat} (h : d.born x ≤ m) : z.embed d m x < (z.scene m).m := by
  have v := d.bound h
  rw [(z.sim m).width] at v
  exact ((z.sim m).ready.2 _ v).1

theorem lt {x y : X} {m : Nat} (h : d.born x ≤ m) (g : d.born y ≤ m) (l : R x y) :
    z.embed d m x < z.embed d m y :=
  (z.scene m).p.strictA (d.order h g l)

theorem travel {m n : Nat} (mn : m ≤ n) :
    ∃ e, Travel (2*r+1) (z.scene m).m (z.scene m).M (z.scene n).m (z.scene n).M e ∧
      ∀ x, d.born x ≤ m → z.embed d n x = e (z.embed d m x) := by
  induction n,mn using Nat.le_induction with
  | base => exact ⟨_,.refl,fun _ _ => rfl⟩
  | succ l ml ih =>
    obtain ⟨e,t,v⟩ := ih
    obtain ⟨a,b,pay,eq⟩ := z.payment l
    refine ⟨((z.scene l).p.move (p.cut l) (p.target l)) ∘ e,?_,?_⟩
    · rw [eq]
      exact t.trans ((Travel.step pay.first).trans (.step pay.second))
    · intro x xm
      rw [Function.comp_apply,← v x xm]
      unfold embed
      rw [eq,d.stable (xm.trans ml)]
      exact (z.scene l).p.oldA pay.cu _

end Play
end Positive.Program
end OmegaY.PTO
#print axioms OmegaY.PTO.Positive.Program.Play.travel

