import OneYTruth.WeakTR.PortProjectPay

/-! Changing ordinary history marks preserves a frame provided the exit marks stay at zero. -/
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


omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem relabel_frame (src : Frame d p₀ f l₀) (data₀ : Total l₁ d)
    (kind : ∀ i k, Kind l₀ i k → Kind l₁ i k)
    (last : ∀ i, Kind l₀ i (exitT A) → MarkAt l₁ i (zero A)) :
    Frame d p₀ f l₁ := by
  have vf {i j} (h : ViaF (lookup p₀) l₀ i j) : ViaF (lookup p₀) l₁ i j :=
    ⟨h.1,kind _ _ h.2⟩
  have vg {i j} (h : ViaG (lookup p₀) l₀ i j) : ViaG (lookup p₀) l₁ i j := by
    obtain ⟨_,m,n,v⟩ := h
    exact ⟨_,m,kind _ _ n,vf v⟩
  refine ⟨src.size,src.edges,src.tree,src.full,data₀,src.words,src.prior,src.chains,
    src.path,?_,?_⟩
  · intro i j k l
    obtain ⟨_,p,q⟩ := src.targets _ _ _ l
    exact ⟨_,p.imp (fun v => ⟨kind _ _ v.1,v.2⟩) (fun v => ⟨kind _ _ v.1,v.2⟩),q⟩
  intro i n
  rcases src.points _ n with
      ⟨k,t⟩|⟨k,t⟩|⟨_,_,p,r⟩|⟨k,_,l,t,_,⟨_,a,b,g⟩,r⟩
  · exact .inl ⟨kind _ _ k,t⟩
  · exact .inr (.inl ⟨kind _ _ k,t⟩)
  · refine .inr (.inr (.inl ⟨_,_,?_,r⟩))
    exact p.imp (fun v => ⟨kind _ _ v.1,vf v.2⟩) (fun v => ⟨kind _ _ v.1,vg v.2⟩)
  exact .inr (.inr (.inr ⟨kind _ _ k,last _ k,l,t,_,⟨_,a,kind _ _ b,vg g⟩,r⟩))

theorem Spine.frame (sp : Spine D d p₀ e p₁)
    (tab : Tables d p₀ f l₀) (raw : Frame e p₁ f' l₁)
    (words : ∀ {i v x y}, D i v → lookup f i x → lookup f' v y → Transport Eq D x y)
    (letters : ∀ i x, lookup f i x → OnLetters D x)
    (kinds : ∀ {i v k}, D i v → Kind l₁ v k → Kind l₀ i k)
    (last : ∀ i, Kind l₀ i (exitT A) → MarkAt l₀ i (zero A)) :
    Frame d p₀ f l₀ := by
  have t : MapOn (BackLabel D l₁) d := by
    intro i n
    obtain ⟨w,p⟩ := sp.all i n
    obtain ⟨_,h⟩ := (raw.data.2 _ (sp.ends p).2).exists
    refine ⟨_,⟨w,p,h⟩,?_⟩
    rintro _ ⟨_,v,l⟩
    obtain rfl := sp.single p v
    exact raw.data.single l h
  obtain ⟨l,_,q⟩ := graph s (D:=BackLabel D l₁)
    (backLabel_low s sp.low _) (finite_num s tab.size) t
  have aux : Tables d p₀ f l :=
    ⟨tab.size,tab.edges,tab.tree,tab.full,q.total t,tab.words⟩
  have r : Pull D d p₀ f l e p₁ f' l₁ := by
    refine ⟨sp.low,sp.single,fun v => sp.ends v,sp.all,fun a b => sp.lt a b,
      fun a b c => (sp.parent a).mpr ⟨_,c,b⟩,fun a _ c _ => (sp.parent a).mp c,?_,
      fun a => words a,fun k => letters _ _ k⟩
    intro i v z p h
    obtain ⟨_,_,b,c⟩ := q.get.mp h
    exact sp.single b p ▸ c
  have kind : ∀ i k, Kind l i k → Kind l₀ i k := by
    rintro i k ⟨_,h⟩
    obtain ⟨_,_,b,c⟩ := q.get.mp h
    exact kinds b ⟨_,c⟩
  exact relabel_frame (r.frame s aux raw) tab.data kind (fun i z => last _ (kind i _ z))

#print axioms Spine.frame

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
