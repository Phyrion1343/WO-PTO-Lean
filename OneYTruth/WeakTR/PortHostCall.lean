import OneYTruth.WeakTR.PortHostAddress

/-! Re-use exactly the old answer at the old port, including its private clip when applicable. -/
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
    (at₀ : D v u) (ord₀ : Ordinary l₀ u) (q₀ : lookup f u h) (q₁ : lookup f' v h')
include dv at₀ ord₀ q₀ q₁

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)
include rs


theorem Display.tender (pay : Tender J b h j m z) : Tender K bound h' j m z := by
  have tail := dv.tail at₀ ord₀ q₀ q₁
  rcases pay with ⟨_,⟨_,_,_,_,_,⟨l,p⟩,c,k,w⟩,n⟩|⟨le,h₀,h₁,h₂,h₃,h₄⟩
  · exact .inl ⟨_,⟨_,_,_,_,_,⟨tail.2 _ _ _ _ l,p⟩,c,k,w⟩,n⟩
  have avail : mem u homes → SizeAt f u b :=
    fun l => LocalAt.call q₀ (dv.rows.2.1 _ l).2.1
      (show Tender J b h j m z from .inr ⟨le,h₀,h₁,h₂,h₃,h₄⟩)
  have ob := rs.ord s
  have l := le.up ob (ob.1 _ rs.above _ rs.coords.start)
  have e₀ := (Rules.Book.dom rs.old).1 _ rs.index _ (le.down rs.coords.base h₂)
  refine .inr ⟨.inl l,h₀.imp (tail.1 _ _ (.inl rfl)) (tail.1 _ _ (.inr (.inl rfl))),
    h₁,h₂,?_,(rs.agree m e₀ _).mp h₄⟩
  intro i y address
  obtain ⟨_,t,_⟩ := (dv.hosts at₀ ord₀ q₀ q₁ rs.coords.base avail i (.inr rfl) y).mp address
  exact h₃ _ _ t

omit ord₀ q₁ in
theorem Display.host_read (read : MayRead f l₀ u j) (pay : Tender J b h j m z) :
    MayRead f' l₁ v j := by
  have ord := read.imp And.left And.left
  obtain ⟨red,blue,away⟩ := dv.sizes at₀ ord
  by_cases k : mem u homes
  · have loc := (dv.rows.2.1 _ k).2.1
    have l := read.position dv.raw (LocalAt.call q₀ loc pay)
    by_cases r : mem u reds
    · have big := Le.up l.2 (rs.ord s) ((rs.ord s).1 _ rs.above _ rs.coords.start)
      exact .inr ⟨(red r).1,_,(red r).2,l.1,.inl big⟩
    have a := blue ⟨k,r⟩
    rcases read with ⟨_,sz⟩|⟨p,_⟩
    · exact .inl ⟨a.1,a.2 _ _ sz (.inl ⟨l.2,rfl⟩)⟩
    exact (tag₀₁ A (pair_split (loc.1.unique dv.raw.data.single p)).2).elim
  obtain ⟨t,y⟩ := away k
  rcases read with ⟨k,h⟩|⟨k,_,h,r⟩
  · exact .inl ⟨t _ k,y _ h⟩
  exact .inr ⟨t _ k,_,y _ h,r⟩

omit ord₀ in
theorem Display.host_call (vis : Frame e p₁ f' l₁) (awake : Awake (tag₁ A) f u)
    (read : MayRead f l₀ u j) (pay : Tender J b h j m z) :
    Awake (tag₁ A) f' v ∧ Guards h' ∧ MayRead f' l₁ v j ∧ Tender K bound h' j m z := by
  have ord := read.imp And.left And.left
  have avail : mem u homes → SizeAt f u b :=
    fun l => LocalAt.call q₀ (dv.rows.2.1 _ l).2.1 pay
  obtain ⟨_,_,t⟩ := awake.resolve_left (fun e => tag₀₁ A e.symm)
  obtain ⟨_,_,a⟩ := dv.host_edge at₀ ord rs.coords.base avail t
  obtain ⟨_,_,word⟩ := vis.words.2 _ _ q₁
  exact ⟨.inr ⟨_,_,a⟩,RealFirst.guards (vis.realFirst s q₁ a) word (vis.initial s q₁),
    dv.host_read s at₀ q₀ rs read pay,dv.tender s at₀ ord q₀ q₁ rs pay⟩

#print axioms Display.host_call

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
