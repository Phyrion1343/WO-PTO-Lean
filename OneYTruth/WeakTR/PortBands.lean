import OneYTruth.WeakTR.PortWakeAudience

/-! §6.1, equation (12). Fibers of the coordinate map, including the unchanged initial interval. -/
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

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


variable (src : Frame d p₀ f l₀) (book : Booked op b f homes tickets Θ₀ cap)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

def Fiber (b tickets y i j : Obj A) :=
  (Le i b ∧ j = i) ∨ (mem b i ∧ ∃ k v w, Register.Later k i ∧
    Coord b tickets y k v ∧ Coord b tickets y i w ∧ Span v w j)

theorem fiber_low (b₀ : Shown B Γ p) (t₀ : Shown B Γ q) (y₀ : Shown B Γ l) (i₀ : Shown B Γ α) (j₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Fiber (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (le_def s i₀ b₀)
      (Defined.arithmetic s (j₀.eq i₀)))
    (Defined.and (Defined.arithmetic s (b₀.mem i₀))
      (by
        refine exObj s ?_
        intro X1 C1 π1 m1 v1 h1
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Register.later_def s (h1.comp ((m2.trans m3).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)))
          (Defined.and (coord_low s (b₀.comp ((m1.trans (m2.trans m3)).ground B)) (t₀.comp ((m1.trans (m2.trans m3)).ground B)) (y₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)))
          (Defined.and (coord_low s (b₀.comp ((m1.trans (m2.trans m3)).ground B)) (t₀.comp ((m1.trans (m2.trans m3)).ground B)) (y₀.comp ((m1.trans (m2.trans m3)).ground B)) (i₀.comp ((m1.trans (m2.trans m3)).ground B)) h3)
          (span_def s (h2.comp (m3.ground B)) h3 (j₀.comp ((m1.trans (m2.trans m3)).ground B)))))))))


section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Fiber.low (r : Fiber b tickets y i j) (o : IsOrd b) (l : Le i b) : j = i :=
  (r.resolve_right (fun h => opposite o l h.1)).2

theorem Coord.low (r : Coord b tickets y i j) (o : IsOrd b) (l : Le i b) : j = i :=
  (r.resolve_right (fun h => opposite o l h.1)).2

include book bank₀

theorem Fiber.upper (hy : mem y homes) (m : HasPlace f i y)
    (p : Fiber b tickets y i j) (q : Coord b tickets y i w) : Le j w := by
  rcases p with ⟨l,rfl⟩|⟨_,_,_,_,_,_,r,t⟩
  · exact .inr (Coord.low q bank₀.base l).symm
  exact book.single hy m bank₀.base r q ▸ t.2
end

include src book bank₀ next₀

theorem Fiber.lower (hy : mem y homes) (m : HasPlace f i y)
    (p : Fiber b tickets y i j) (q : Coord b tickets y k v) (lt : mem k i) : mem v j := by
  rcases p with ⟨l,rfl⟩|⟨_,a,u,w,r,t,l,h⟩
  · rwa [Coord.low q bank₀.base (.inl (l.down bank₀.base lt))]
  have o := member_ord bank₀.cap (book.boundary bank₀ hy m l)
  rcases r.2 _ lt with z|rfl
  · have m' := m.earlier src.words (.inl r.1)
      (Le.up (at_zero (member_ord (member_ord (m.ord src.words) r.1) z)).symm
        (member_ord (m.ord src.words) r.1) z)
    exact (Le.ord h.2 o).1 _ h.1 _ (book.strict s src bank₀ next₀ hy m' q t z)
  rcases at_zero (member_ord (m.ord src.words) r.1) with rfl|a'
  · have z := (at_zero bank₀.base).symm
    rw [Coord.low q bank₀.base z,← Coord.low t bank₀.base z]
    exact h.1
  exact book.single hy (m.earlier src.words (.inl r.1) a') bank₀.base t q ▸ h.1

theorem Fiber.pos (hy : mem y homes) (m : HasPlace f i y) (p : Fiber b tickets y i j) :
    mem (zero A) j :=
  p.lower s src book bank₀ next₀ hy m (.inl ⟨(at_zero bank₀.base).symm,rfl⟩)
    (m.pos src.words)

theorem Fiber.strict (hy : mem y homes) (m : HasPlace f i y)
    (p : Fiber b tickets y i j) (q : Fiber b tickets y k v) (lt : mem k i) : mem v j := by
  have hi := m.ord src.words
  have ok := member_ord hi lt
  rcases at_zero ok with rfl|h
  · rw [q.low bank₀.base (at_zero bank₀.base).symm]
    exact p.pos s src book bank₀ next₀ hy m
  have low := m.earlier src.words (.inl lt) h
  obtain ⟨w,u⟩ := book.coord hy low bank₀.base ok
  obtain ⟨_,t⟩ := book.coord hy m bank₀.base hi
  have o := member_ord bank₀.cap (book.boundary bank₀ hy m t)
  exact (q.upper book bank₀ hy low u).up ((p.upper book bank₀ hy m t).ord o)
    (p.lower s src book bank₀ next₀ hy m u lt)

#print axioms Fiber.strict

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
