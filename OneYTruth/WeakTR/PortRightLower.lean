import OneYTruth.WeakTR.PortRightPoints

/-! Row ancestry under heat. Rows inserted in one gap may all come from the same source row. -/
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

open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual
variable (hot : Burn d p₀ f l₀ u x r c b g h e p₂ W₀ l₂)
include hot

theorem lower_origin (p : Image h k i v) (rt : RouteAt f l₀ r x i k a j)
    (l : mem m j) (o : IsOrd j) (pos : mem (zero A) m) :
    ∃ n, RouteAt f l₀ r x i k n m ∧ mem (zero A) n ∧ Le n a := by
  rcases rt with ⟨cy,t⟩|⟨off,rfl⟩
  · have ok := hot.count p
    obtain ⟨n,g⟩ := Slide.total s hot.ord ok hot.positive (member_ord o l)
    refine ⟨_,.inl ⟨cy,g⟩,(g.lower s ok (.inl ⟨hot.positive,rfl⟩)).mp pos,?_⟩
    rcases g with g|⟨rfl,q⟩
    · exact .inl ((t.lower s ok g).mp l)
    rcases t with t|⟨rfl,_⟩
    · exact (inserted_lt s ok t q).mp l
    exact .inr rfl
  exact ⟨_,.inr ⟨off,rfl⟩,pos,.inl l⟩

theorem seam_path (p : Image h k x v) (q : Image h k' x w) (n : Register.Later k' k) :
    Trace (lookup p₂) v w := by
  have pay := hot.fire.payment hot.src
  have l := hot.fire.1.1.1
  have tr := hot.src.path _ _ _ pay
  obtain ⟨b₀,t,_⟩ := (hot.map.eq _ _ _).mp p
  obtain ⟨_,_,e,m,_,c₀,r⟩ := bottom_parent s hot.src.tree hot.map l tr b₀ n p
  have b := bottom_copies s hot.src.tree hot.map l tr
  rw [Encodes.eq hot.ed]
  have z := tr.tail s hot.src.tree.inside l hot.src.tree.low hot.src.tree.single e
    (fun d => SetTree.irrefl _ (d ▸ t))
  exact b.chain s (.inl (b₀.down hot.map.count n.1)) m z c₀ q r

variable {ht₀ : ModelOf numberTruth B.test B.sets}
variable (jt : JointStep ht₀ M ι₀ ι₁ D d p₀ f l₀ x u x' u' c (tag₁ A) (zero A) b g e h b' g' e' h')
include jt
theorem ordinary_meets (p : Image h k i v) (ord : Ordinary l₀ i) (q : Link W₀ j v w) :
    Trace (lookup p₂) v w ∧ Meets W₀ j v w ∧ Kind l₂ w (normal A) := by
  obtain ⟨l,m,_⟩ := (hot.map.eq _ _ _).mp p
  rcases hot.origins s p ord q with ⟨a,y,rt,b₀,t⟩|⟨rfl,k',n,t⟩
  · have d₀ := hot.src.targets.target b₀
    have pt := bottom_copies s hot.src.tree hot.map hot.fire.1.1.1
      (hot.src.path _ _ _ (hot.fire.payment hot.src))
    refine ⟨?_,?_,(kind_image s hot.map hot.lab t).mpr (jt.src.ordinary d₀)⟩
    · rw [Encodes.eq hot.ed]
      exact pt.path s l m (hot.src.path _ _ _ b₀) p t
    intro z pos u₀
    obtain ⟨_,g,h₀,d⟩ := lower_origin s hot p rt u₀ (q.pos hot.tab.words).2 pos
    exact (hot.path s p ord (lower_path hot.src h₀ d b₀) g t).1
  refine ⟨seam_path s hot p t n,?_,(kind_image s hot.map hot.lab t).mpr hot.fire.owner⟩
  intro z pos u₀
  obtain ⟨_,u₁⟩ := plus s hot.ord (hot.count p)
  have r := ((hot.head_place s p u₁).mp (link_place q)).2
  exact .edge (hot.head_down s p n t pos u₁ (u₁.ord.1 _ r _ u₀))
#print axioms ordinary_meets

end Actual

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
