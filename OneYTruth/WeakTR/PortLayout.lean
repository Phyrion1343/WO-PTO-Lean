import OneYTruth.WeakTR.PortRectangle

/-! The address space of formula (2) has one unchanged prefix [0,u) and exactly n further copies of [x,u). -/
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

theorem tile_def (x₀ : Shown B Γ p) (u₀ : Shown B Γ q) (a₀ : Shown B Γ l) (z₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Tile (p τ) (q τ) (l τ) (α τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans m2).ground B)).eq ((h1.comp (m2.ground B)).pair h2)))
      (Defined.and (le_def s (h1.comp (m2.ground B)) (a₀.comp ((m1.trans m2).ground B)))
      (Defined.and (Defined.arithmetic s (h2.mem (u₀.comp ((m1.trans m2).ground B))))
      (Defined.or (Defined.arithmetic s ((h1.comp (m2.ground B)).eq (Expr.const _ (zero A))))
        (le_def s (x₀.comp ((m1.trans m2).ground B)) h2))))))

structure Layout (x u a d g e : Obj A) : Prop where
  old : mem u (omega A)
  copies : mem a (omega A)
  first : mem x u
  tiles : ∀ z, mem z d ↔ Tile x u a z
  order : Ordered d Precedes
  pos : Positions d Precedes g e
  size : mem e (omega A)

theorem layout (v : mem u (omega A)) (n : mem a (omega A)) (l : mem x u) :
    ∃ d g e, Layout x u a d g e := by
  obtain ⟨b,m,h⟩ := Register.next_index n
  have o := member_ord (omega_ord _) h
  obtain ⟨f,t⟩ := rows s b u
  have r₀ := ordered_product s o (member_ord (omega_ord _) v) t
  have w : Wide (Tile x u a) := fun z => tile_def s (.const _ _) (.const _ _) (.const _ _) z
  obtain ⟨d,q⟩ := Wide.separate s (P:=Tile x u a) w f
  have r := Ordered.suborder r₀ (d:=d) (fun _ p => ((q _).mp p).1)
  obtain ⟨g,e,p⟩ := r.positions s
  have c := finite_rows s (finite_num s h) (finite_num s v) t
  have y := SmallSet.sub s c (b:=d) (fun _ h => ((q _).mp h).1)
  refine ⟨d,g,e,v,n,l,?_,r,p,finite_type s r p y⟩
  intro z
  refine (q z).trans (and_iff_right_of_imp ?_)
  rintro ⟨k,i,rfl,w,q,_⟩
  exact (t _).mpr ⟨_,_,rfl,(before_mem m o _).mpr w,q⟩

variable (c₀ : Layout x u a d g e)
include c₀

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Layout.total (l : Le k a) (h : mem i u) (v : k = zero A ∨ Le x i) :
    ∃ j, lookup g (pair k i) j ∧ mem j e :=
  c₀.pos.at_point ((c₀.tiles _).mpr (tile_iff.mpr ⟨l,h,v⟩))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Layout.coordinates (h : lookup g (pair k i) j) :
    Le k a ∧ mem i u ∧ (k = zero A ∨ Le x i) :=
  tile_iff.mp ((c₀.tiles _).mp (c₀.pos.domain.domain h))

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Layout.ord : IsOrd u := member_ord (omega_ord _) c₀.old

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Layout.count : IsOrd a := member_ord (omega_ord _) c₀.copies

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Layout.lt (p : lookup g (pair k i) v) (q : lookup g (pair k' j) w) :
    mem v w ↔ lowers k' j k i := (c₀.pos.lt c₀.order p q).trans pair_before

omit [Nonempty R] in
theorem Layout.initial (h : mem i u) : lookup g (pair (zero A) i) i := by
  let P (j : Obj A) := mem j u → lookup g (pair (zero A) j) j
  have l : Wide P := fun j => Defined.arithmetic s
    ((j.mem (.const _ u)).imp ((Expr.const _ g).entry ((Expr.const _ (zero A)).pair j) j))
  refine Wide.induct s (P:=P) l ?_ i h
  intro j ih m
  have z : Le (zero A) a := (at_zero c₀.count).symm
  obtain ⟨v,p,_⟩ := c₀.total z m (.inl rfl)
  suffices v = j by exact this ▸ p
  apply SetTree.ext
  intro y
  rw [c₀.pos.predecessors _ _ p]
  constructor
  · rintro ⟨_,n,h,q⟩
    obtain ⟨k,b,rfl,_,t,_⟩ := (c₀.tiles _).mp n
    rcases pair_before.mp h with h|⟨rfl,lt⟩
    · exact (SetTree.zero _ _ h).elim
    rwa [c₀.pos.domain.single q (ih _ lt t)]
  intro w
  have t := c₀.ord.1 _ m _ w
  exact ⟨_,(c₀.tiles _).mpr ⟨_,_,rfl,z,t,.inl rfl⟩,pair_before.mpr (.inr ⟨rfl,w⟩),ih y w t⟩

#print axioms layout
#print axioms Layout.initial
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
