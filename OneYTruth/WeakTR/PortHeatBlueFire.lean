import OneYTruth.WeakTR.PortHeatBlueCone

/-! The visible chip, its pivot and its entire cone satisfy the actual heat rule of §1.4. -/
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

variable (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (fire : Firing d p₀ f l₀ u x r) (cut : D x' x) (last₀ : D v u)
    (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
include dv fire nr

include bank₀ next₀
omit fire nr in
theorem Display.cover (p : D y' y) (ord : Ordinary l₀ y) (clean : ¬mem y reds)
    (pl : HasPlace f' j y') : ∃ i, HasPlace f i y ∧ Position b homes tickets y i j := by
  obtain ⟨_,sz,pos⟩ := (dv.raw.points _ (dv.audience.spine.ends p).2).positive
  obtain ⟨_,blue,foreign⟩ := dv.sizes p ord
  by_cases hy : mem y homes
  · have m := SizeAt.place sz ⟨pos,.inr rfl⟩
    obtain ⟨_,t⟩ := dv.bill.1.coord hy m bank₀.base (m.ord dv.raw.words)
    obtain ⟨_,a,b⟩ := dv.bill.1.cover s dv.raw bank₀ next₀ hy sz t
      (pl.span dv.tables.words ((blue ⟨hy,clean⟩).2 _ _ sz t))
    exact ⟨_,SizeAt.place sz a,.inl ⟨hy,b⟩⟩
  exact ⟨_,SizeAt.place sz (pl.span dv.tables.words ((foreign hy).2 _ sz)),.inr ⟨hy,rfl⟩⟩

include pivot cut
variable (vis : Frame e p₁ f' l₁)
include vis

theorem Display.heat_ok : HeatOK f' l₁ r' x' := by
  have sp := dv.audience.spine
  constructor
  · intro i cone
    have n : mem i e := by
      rcases cone.1 with ⟨_,a⟩|⟨_,a⟩ <;> exact vis.data.domain a
    obtain ⟨y,p⟩ := sp.all _ n
    have cy := (dv.exact_cone s fire cut nr pivot bank₀ next₀ vis p).mp cone
    have clean := dv.cone_clean s fire nr (sp.ends p).2 cy
    obtain ⟨kind,full⟩ := fire.2.2.2.1 _ cy
    refine ⟨dv.sizes.normal p kind clean,?_⟩
    intro ne w j z a m l
    obtain ⟨i₁,⟨_,_,h,t⟩,pos⟩ := dv.cover s bank₀ next₀ p cy.1 clean ⟨_,_,a,m⟩
    have hi : Le r i₁ := by
      rcases SetTree.Build.compare _ _ (HasPlace.ord ⟨_,_,h,t⟩ dv.raw.words)
        fire.2.2.1.1 with q|q
      · have low := (dv.prefix_row s fire pivot bank₀ next₀ (sp.ends p).2 cy ⟨_,_,h,t⟩ pos).mpr q
        exact (SetTree.irrefl _ (l.up pivot.ord low)).elim
      exact q.symm.imp id Eq.symm
    obtain ⟨z₁,rfl,c₁⟩ := full (fun e => ne (sp.inj vis.tree.ord p (e.symm ▸ cut))) _ _ _ h t hi
    have e : Link f i₁ y z₁ := ⟨_,h,t⟩
    obtain ⟨_,v₁⟩ := dv.audience.ordinary dv.raw
      (dv.raw.inside _ _ _ (sp.ends p).2 e) c₁.1
    have edge := (dv.links p cy.1).mpr ⟨_,_,e,pos,v₁⟩
    obtain ⟨_,_,word⟩ := vis.words.2 _ _ a
    exact ⟨_,word.unique m ((Link.address vis.words a).mp edge),
      dv.image_cone s fire cut nr pivot bank₀ next₀ v₁ c₁⟩
  intro i j y o l e cy
  have n := (vis.prior _ _ _ e).1
  obtain ⟨_,a⟩ := sp.all _ n
  obtain ⟨_,b⟩ := sp.all _ (vis.inside _ _ _ n e)
  have z := (dv.exact_cone s fire cut nr pivot bank₀ next₀ vis b).mp cy
  have ord := dv.into_clean a b o e (dv.cone_clean s fire nr (sp.ends b).2 z)
  obtain ⟨_,_,w,t,c⟩ := (dv.links a ord).mp e
  obtain rfl := sp.single c b
  exact dv.image_cone s fire cut nr pivot bank₀ next₀ a
    (dv.no_entry s fire pivot bank₀ next₀ ord w z t l).2

include last₀ in
theorem Display.fire_visible : Firing e p₁ f' l₁ v x' r' :=
  ⟨dv.audience.bare s vis dv.raw last₀ fire.1,
    dv.read_owner last₀ cut fire.2.1 nr,dv.pivot_height fire cut nr pivot,
    dv.heat_ok s fire cut nr pivot bank₀ next₀ vis⟩

#print axioms Display.fire_visible

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
