import OneYTruth.WeakTR.PortTicketEmbedding

/-! §6.2. Above a blue heat base all intervals have unit width. At the base the new coordinate is the successor of the owner's actual image length. -/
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


variable (src : Frame d p₀ f l₀) (rows : LocalRows b d f l₀ homes reds)
    (bill : TicketRows op cost k₀ b d p₀ f l₀ homes reds tickets Θ₀ cap)

include src rows bill

theorem TicketRows.align (hy : mem y homes) (p : Trace (Link f j) y x)
    (o : IsOrd j) (q : Le i j) (l : HasPlace f i x)
    (t : Coord b tickets y i v) : Coord b tickets x i v := by
  rcases t with a|⟨a,_,u⟩
  · exact .inl a
  exact .inr ⟨a,_,bill.follow s src rows hy p o a q l u⟩

variable (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

omit src rows in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem TicketRows.unit (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (hy : mem y homes) (h : mem b i) (m : HasPlace f i y) (p : Peak f i y x)
    (blue : ¬mem x reds) (t : Coord b tickets y i w) :
    ∃ j v, Register.Later j i ∧ Coord b tickets y j v ∧ Register.Later v w := by
  rcases t with ⟨u,_⟩|⟨_,k,r⟩
  · exact (opposite bank₀.base u h).elim
  obtain rfl := (bill.2.1 y i k w x hy h m r p).1 blue
  obtain ⟨n,a,⟨j,v,l,u,q⟩,_⟩ := bill.1.entry hy h m r
  have z := (bank₀.rule _ (bank₀.ord.1 _ next₀.1 _ n) _ _).mp q
  exact ⟨_,_,l,u,z.unit (member_ord z.1 z.2.1)⟩

include bank₀ next₀

theorem TicketRows.blue_tail (r : Blue homes reds x) (h : HeightAt f x c)
    (n : mem y d) (q : Cone f l₀ c x y) (l : Le c j) (m : HasPlace f j y)
    (t : Coord b tickets y j w) :
    ∃ i v, Register.Later i j ∧ Coord b tickets y i v ∧ Register.Later v w := by
  obtain ⟨hy,u⟩ := rows.blue_cone s src r h n q
  obtain ⟨_,p,b₀⟩ := u _ l m
  have hj := l.down (m.ord src.words) ((rows.2.1 _ r.1).2.1.tall src.words h)
  exact bill.unit bank₀ next₀ hy.1 hj m p b₀.2 t

theorem TicketRows.blue_base (r : Blue homes reds x) (h : HeightAt f x c)
    (n : mem y d) (q : Interior f l₀ c x y) (sz : SizeAt f x a)
    (pos : mem (zero A) a) (l : Coord b tickets x a v) (t : Coord b tickets y c w) :
    Register.Later v w := by
  obtain ⟨_,e,_⟩ := q.at_base s src n
  obtain ⟨j,v',z,u,k⟩ := bill.blue_tail s src rows bank₀ next₀ r h n q.1
    (.inr rfl) (link_place e) t
  have hy := (rows.at_heat s src n q.1 h).mpr r.1
  obtain ⟨o,_,p,a'⟩ := h
  obtain rfl := sz.unique src.words p
  obtain rfl := before_eq z a'
  have place := SizeAt.place sz ⟨pos,.inr rfl⟩
  have eq := bill.1.single r.1 place bank₀.base
    (bill.align s src rows hy q.1.2 o (.inl z.1) place u) l
  exact eq ▸ k

#print axioms TicketRows.blue_base
#print axioms TicketRows.blue_tail

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
