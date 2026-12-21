import OneYTruth.WeakTR.PortCarryHidden

/-! No hidden columns are gained or lost. The entire previous history can be used for the copied receipt. -/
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

variable (pr : Projection J D scene key out top d p₀ f l₀ d' p₁ f' l₁)
    (cw : CopyWindow D d d' p₁ x x' u u')
include pr cw
variable (lg : AddressMap x' u' a b' g' e' h')
include lg
variable (ed : CopyEdges D p₁ g' h' x' u' u d' p₃)
    (wd : CopyWords f' l₁ g' h' x' u' e' W₁)
    (lab : Labels l₁ g' e' l₃ ∨ ∃ m, SiblingData l₁ g' x' m e' l₃)
    (raw : Frame e' p₃ W₁ l₃)
include ed wd lab raw
variable (sm : AddressMap x u a b g e h)
    (sp : Spine (Twin D g g') e p₂ e' p₃)
    (vis : Preorder (lookup p₂) e)
include sm sp vis

theorem CopyWindow.cover (w : Obj A) (n : mem w e') :
    (∃ v, Twin D g g' v w) ∨
      ∃ i z k v, mem z d' ∧ Hidden D p₀ p₁ i z ∧ lookup g' (pair k z) w ∧
        lookup g (pair k i) v ∧ Hidden (Twin D g g') p₂ p₃ v w := by
  obtain ⟨_,tile⟩ := (lg.pos.onto _).mp n
  obtain ⟨k,z,rfl,_,t,_⟩ := (lg.tiles _).mp (lg.pos.domain.domain tile)
  have m := cw.limit.down pr.raw.tree.ord t
  rcases pr.cover z m with ⟨i,p⟩|⟨i,q⟩
  · have r : mem i u := by
      rcases cw.endpt with ⟨rfl,_⟩|⟨l,_⟩
      · exact (pr.spine.ends p).1
      exact (pr.spine.lt p l).mpr t
    obtain ⟨_,_,b⟩ := Twin.preimage sm lg (cw.block pr) p r tile
    exact .inl ⟨_,b⟩
  obtain ⟨_,l,v⟩ := cw.place s pr lg ed wd lab raw sm sp vis q m tile
  exact .inr ⟨_,_,_,_,m,q,tile,l,v⟩

theorem CopyWindow.source (l : lookup g (pair k i) v) (n : mem w e')
    (p : Hidden (Twin D g g') p₂ p₃ v w) :
    ∃ z, mem z d' ∧ Hidden D p₀ p₁ i z ∧ lookup g' (pair k z) w := by
  obtain ⟨_,_,_,_,m,q,tile,l',v'⟩ :=
    (cw.cover s pr lg ed wd lab raw sm sp vis w n).resolve_left
      (fun ⟨_,b⟩ => p.not_visible s sp vis raw.tree b)
  obtain rfl := p.unique s sp vis raw.tree v'
  obtain ⟨rfl,rfl⟩ := pair_split (sm.pos.injective sm.order l l')
  exact ⟨_,m,q,tile⟩

theorem CopyWindow.receipt (t : D i j) (l : lookup g (pair k i) v)
    (host : lookup g' (pair k j) v')
    (old : Receipt J D scene key out top p₀ i j d' p₁ f' l₁ m n₀) :
    Receipt J (Twin D g g') scene key out top p₂ v v' e' p₃ W₁ l₃ m n₀ := by
  have src₀ := fun w (q : mem w e') p => cw.source s pr lg ed wd lab raw sm sp vis l q p
  rcases old with ⟨rfl,y⟩|⟨_,⟨r,r₀,r₁,r₂,r₃,rfl,src,n,par,hid⟩,b⟩
  · refine .inl ⟨rfl,?_⟩
    intro w q p
    obtain ⟨_,k,h,_⟩ := src₀ w q p
    exact y _ k h
  have hidden := fun y z a => ((hid z).mp ⟨y,a⟩).2
  have result := cw.parcel s pr lg ed wd lab raw src par hidden t host
  obtain ⟨g₀,eq⟩ := code_row s result.low result.single src.size (fun _ _ a => (result.ends a).1)
  refine .inr ⟨_,⟨_,_,_,_,g₀,rfl,src,n,eq ▸ result,?_⟩,b⟩
  intro w
  rw [← eq]
  constructor
  · rintro ⟨_,z,a,p⟩
    have r := hidden _ _ a
    have u₀ := (par.ends a).2
    have u₁ := CopyWindow.hidden_tile s pr lg host t r u₀ p
    exact ⟨lg.target s p,cw.carry s pr lg ed wd lab raw sm sp vis t l host r u₀ u₁⟩
  rintro ⟨q,p⟩
  obtain ⟨_,k,h,y⟩ := src₀ w q p
  obtain ⟨_,a⟩ := (hid _).mpr ⟨k,h⟩
  exact ⟨_,_,a,lg.origin s y⟩

#print axioms CopyWindow.receipt

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
