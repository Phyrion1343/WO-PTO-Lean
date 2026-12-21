import OneYTruth.WeakTR.PortSurvive

/-! Structural part of the mixed game. Each table is coded extensionally. -/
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
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

def Entries (f d : Obj A) := Exact (lookup f) d f
def Total (f d : Obj A) := Entries f d ∧ MapOn (lookup f) d

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.entries (p : Exact K d f) : Entries f d := by
  intro z
  rw [p z]
  constructor
  · rintro ⟨_,_,rfl,l,q⟩
    exact ⟨_,_,rfl,l,p.get.mpr ⟨l,q⟩⟩
  rintro ⟨_,_,rfl,l,q⟩
  exact ⟨_,_,rfl,l,(p.get.mp q).2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Exact.total (p : Exact K d f) (q : MapOn K d) : Total f d := by
  refine ⟨p.entries,?_⟩
  intro i m
  obtain ⟨_,v,h⟩ := q _ m
  exact ⟨_,p.get.mpr ⟨m,v⟩,fun _ l => h _ (p.get.mp l).2⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Total.single (p : Total f d) : Single (lookup f) := Exact.single p.1 p.2

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Total.domain (p : Total f d) (q : lookup f i w) : mem i d :=
  ((Exact.get p.1).mp q).1

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Total.restrict (p : Total f d) (o : IsOrd d) (v : mem u d) :
    MapOn (lookup f) u := fun _ m => p.2 _ (o.1 _ v _ m)

structure Frame (d p f l : Obj A) : Prop where
  size : mem d (omega A)
  edges : Entries p d
  tree : Preorder (lookup p) d
  full : Total f d
  data : Total l d
  words : HasWords f d
  prior : Earlier f d
  chains : Chains f
  path : Ancestral (lookup p) f
  targets : Within f l
  points : ∀ i, mem i d → Point (lookup p) d f l i

variable (frm : Frame d p₀ f l₀)
include frm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.word (l : mem i d) : ∃ w, lookup f i w := (frm.full.2 _ l).exists

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.mark (l : mem i d) : ∃ m, MarkAt l₀ i m := by
  have p : ∃ k, Kind l₀ i k := by
    rcases frm.points _ l with ⟨c,_⟩|⟨c,_⟩|⟨_,_,p,_⟩|⟨c,_⟩
    · exact ⟨_,c⟩
    · exact ⟨_,c⟩
    · rcases p.chip with c|c <;> exact ⟨_,c⟩
    exact ⟨_,c⟩
  obtain ⟨k,m,h⟩ := p
  exact ⟨m,k,h⟩

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Frame.input (v : Link f j u x) (q : ListAt f u x j a t) : Input f d x u j a t := by
  obtain ⟨_,c,b⟩ := frm.targets _ _ _ v
  have n := (frm.prior _ _ _ v).1
  exact ⟨frm.words,fun _ m => frm.word (frm.tree.ord.1 _ n _ m),frm.prior,frm.chains,v,
    fun _ _ w z _ l => c.fits frm.words b l ⟨_,w,z⟩,q⟩

theorem Frame.initial (l : lookup f x w) : Initial w := by
  intro i j y a b
  have v : Link f j x y := ⟨_,l,a⟩
  rcases b.2 with q|q
  · obtain ⟨_,k,_⟩ := frm.chains.payer s frm.words frm.prior
      (member_ord frm.tree.ord (frm.prior _ _ _ v).1) v b.1 q
    exact ⟨_,(Link.address frm.words l).mp k⟩
  exact ⟨_,q.symm ▸ a⟩

theorem Frame.order : Nonincreasing f := frm.chains.nonincreasing s frm.words frm.prior frm.tree.ord

#print axioms Frame.input
#print axioms Frame.initial
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
