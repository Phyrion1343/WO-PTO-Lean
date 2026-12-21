import OneYTruth.WeakTR.PortHeatTranslate

/-! Separate table data from admissibility of the result. The latter is obtained from the display for a simulated step. -/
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


structure Burn (d p f l u x r c a g h e q w t : Obj A) : Prop where
  src : Frame d p f l
  fire : Firing d p f l u x r
  map : AddressMap x u c a g e h
  ed : Forest.Edges p g x u q
  wd : HotWords f l r g h x e w
  lab : Labels l g e t
  tab : Tables e q w t

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Burn.block (tgt : Frame d' p₂ W₀ l₂) :
    BlockCopy d p₀ f l₀ u x c a' g h d' p₂ W₀ l₂ :=
  ⟨hot.src,hot.fire.1,hot.fire.root.1,hot.src.path _ _ _ (hot.fire.payment hot.src),
    hot.map,hot.ed,.inr (.inr ⟨_,hot.wd⟩),hot.lab,tgt⟩

theorem Burn.old (n : mem y u) : mem y d := hot.src.tree.ord.1 _ hot.fire.1.1.1 _ n

theorem Burn.positive : mem (zero A) r := ((hot.fire.payment hot.src).pos hot.src.words).1

theorem Burn.ord : IsOrd r := hot.fire.2.2.1.1

theorem Burn.count (p : Image h k y v) : IsOrd k :=
  ((hot.map.eq _ _ _).mp p).1.ord hot.map.count

theorem Burn.member (p : Image h k y v) : mem y d :=
  hot.old ((hot.map.eq _ _ _).mp p).2.1

theorem Burn.starts (p : Image h k y v) (l : Le x y) (q : lookup W₀ v w) :
    HotColumn f l₀ r h x k y w :=
  (hot.wd.get hot.map (hot.map.block p l)).mp q

theorem Burn.seam (p : Image h k x v) (n : mem (zero A) k) (q : lookup W₀ v w) :
    HotSeam r h x k w := by
  rcases hot.starts p (.inr rfl) q with ⟨e,_⟩|⟨_,⟨_,a⟩|⟨ne,_⟩⟩
  · exact (SetTree.irrefl _ (e ▸ n)).elim
  · exact a
  exact (ne rfl).elim

theorem Burn.all (p : Image h k y v) (q : lookup f y w) : OnLetters (Image h k) w :=
  hot.src.letters q ((hot.map.eq _ _ _).mp p).2.1 hot.map.ord
    (fun _ => hot.map.full ((hot.map.eq _ _ _).mp p).1)

end

omit [Nonempty R] in
theorem Burn.fixed (p : Image h k y v) (q : lookup f y w) (l : k = zero A ∨ mem y x) :
    Transport Eq (Image h k) w w ∧ lookup W₀ v w := by
  obtain ⟨n,m,_⟩ := (hot.map.eq _ _ _).mp p
  obtain ⟨_,_,t⟩ := hot.src.words.2 _ _ q
  have eq : v = y := hot.map.single _ p (by
    rcases l with rfl|b
    · exact hot.map.original s m
    exact hot.map.fixed n b)
  subst v
  refine ⟨unchanged_word t (hot.map.single _) ?_,
    (hot.wd.get hot.map (hot.map.initial s m)).mpr (.inl ⟨rfl,q⟩)⟩
  intro a b z d
  have h := (hot.src.prior _ _ _ ⟨_,q,_,_,d,(t.limits d).2.1,.inr rfl⟩).2
  rcases l with rfl|b
  · exact hot.map.original s (hot.map.ord.1 _ m _ h)
  exact hot.map.fixed n ((member_ord hot.map.ord hot.map.first).1 _ b _ h)

omit [Nonempty R] in
theorem Burn.cold (p : Image h k y v) (q : lookup f y w) (a : lookup W₀ v w')
    (l : ¬Warm f l₀ r x y) (ne : y ≠ x) : Transport Eq (Image h k) w w' := by
  obtain ⟨_,_,⟨m,_⟩|⟨m,_⟩⟩ := (hot.map.eq _ _ _).mp p
  · obtain ⟨t,r⟩ := hot.fixed s p q (.inr m)
    exact hot.tab.full.single r a ▸ t
  rcases hot.starts p m a with ⟨e,u⟩|⟨_,⟨e,_⟩|⟨_,_,u,h⟩⟩
  · obtain rfl := hot.src.full.single q u
    exact (hot.fixed s p q (.inl e)).1
  · exact (ne e).elim
  obtain rfl := hot.src.full.single q u
  exact (h.resolve_left (fun t => l t.1)).2

omit [Nonempty R] in
theorem Burn.mirror (p : Image h k y v) (l : ¬Warm f l₀ r x y) (ne : y ≠ x) :
    Mirror f W₀ h k y v := by
  obtain ⟨_,a⟩ := hot.src.word (hot.member p)
  obtain ⟨_,b⟩ := (hot.tab.full.2 _ (hot.map.bound s p)).exists
  exact Copied.mirror ⟨_,_,a,b,hot.cold s p a b l ne⟩ hot.src.words hot.tab.words

#print axioms Burn.mirror

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
