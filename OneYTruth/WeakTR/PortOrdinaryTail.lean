import OneYTruth.WeakTR.PortOrdinaryLinks

/-! Private intervals are never re-created pointwise. Restrict both old tails at the same cut, using that neither inserted prefix contains a private segment. -/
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

variable (pay : OrdinaryCopy d p₀ f l₀ u x j c t a' g h d' p₂ W₀ l₂)
include pay




variable {t' : Obj A}
variable (rs₀ : RepSet h reds reds') (hs₀ : RepSet h homes homes') (ts₀ : Carried h tickets tickets')
    (sh : OrdinaryCopy e p₁ f' l₁ v x' j' c t' b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u)
    (can : CanPay f l₀ u j) (lift : LiftList b homes tickets u t t')
include sh dv

variable (rs : Reserve s J K op cost a b scene top good lib T Θ₀ Θ₁ cap bound high)


omit sh dv in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem OrdinaryCopy.sizes_help (a : SizeAt f y b) (p : lookup f y z) :
    Word (zero A) b z := by
  obtain ⟨_,q,w⟩ := a
  exact pay.src.full.single q p ▸ w

omit pay sh dv in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem SameTail.real_prefix (a : SameTail w w')
    (q : Word (zero A) e f') (u : Word (zero A) a' w) (v : Word (zero A) a' w')
    (l : Le m e) (h₀ : Splice f w m a' h) (h₁ : Splice f' w' m a' h')
    (real : ∀ i, InPort i m → ∃ x, Address f' i x) : SameTail h h' := by
  obtain ⟨_,_,x,y,j⟩ := h₀
  obtain ⟨_,_,z,t,k⟩ := h₁
  refine SameTail.join ?_ (a.restrict u v y t u.finish) j k
  constructor
  · intro i r out pos
    obtain ⟨n,v⟩ := (z.at_pos q (l.ord q.finish)).mp pos
    obtain ⟨_,h⟩ := real _ n
    exact (out.ne _ (q.unique v h)).elim
  intro b c t r pos
  obtain ⟨b',c',h,lo,hi,lt⟩ := z.spec.mp pos
  have oc := hi.2.1.ord (l.ord q.finish)
  have n := lo.2.1.up oc lt
  obtain ⟨_,w⟩ := real _ ⟨n,hi.2.1⟩
  exact (private_ne _ _ _ (q.unique ⟨_,_,h,lo.1.up oc lt,hi.1⟩ w)).elim

include cut can lift rs in
theorem OrdinaryCopy.tail (p : Image g k y r) (q : Image g' k z w)
    (c₀ : D z y) (ord : Ordinary l₀ y)
    (qw : lookup W₁ w w') (pr : lookup W₀ r r') (out : ¬mem y homes) : SameTail w' r' := by
  obtain ⟨_,a⟩ := pay.inp.all _ (pay.map.coordinates p).2.1
  obtain ⟨_,d⟩ := sh.inp.all _ (sh.map.coordinates q).2.1
  have tail := (dv.letters c₀ ord d a).2.2 out
  have sp := dv.audience.spine
  rcases pay.column s p pr a with ⟨h₀,l⟩|⟨rfl,n,_,_,_,_,_,_,_,b₀,u₀,_,_,e₀,_,le₀,z₀,t₀⟩
  · have ne : k = zero A ∨ z ≠ x' :=
      h₀.imp_right (fun h eq => h (sp.single c₀ (eq.symm ▸ cut)))
    have y := (sh.column s q qw d).resolve_right (fun h => ne.elim
      (fun e => SetTree.irrefl _ (e ▸ h.2.1)) (fun a => a h.1))
    exact ((SameTail.forward y.2).trans tail).trans (SameTail.moved l)
  obtain rfl := sp.inj sh.src.tree.ord c₀ cut
  obtain ⟨_,_,_,_,_,_,_,_,_,b₁,u₁,_,_,e₁,_,_,z₁,_⟩ :=
    (sh.column s q qw d).resolve_left (fun a => SetTree.irrefl _
      ((a.1.resolve_right (fun n => n rfl)) ▸ n))
  obtain ⟨_,b₂,m₀⟩ := (lift _ _).mp b₁
  obtain rfl := pay.lst.2.2.2 b₂ b₀
  obtain rfl := (Endpoint.away out).mp (dv.bill.end_border s dv.raw dv.rows rs.coords pay.hit
    pay.lst can (pay.lst.at_index b₀).2 m₀)
  have sz := ((dv.sizes c₀ ord).2.2 out).2 _ ⟨_,a,u₀⟩
  obtain rfl := sz.unique sh.src.words ⟨_,d,u₁⟩
  exact tail.real_prefix e₀ u₁ u₀ le₀ z₁ z₀ t₀

#print axioms OrdinaryCopy.tail

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
