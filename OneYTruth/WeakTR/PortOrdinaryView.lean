import OneYTruth.WeakTR.PortOrdinaryTail

/-! Sizes and the untouched upper tail of each visible word, including all the padding of a red root. -/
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
theorem OrdinaryCopy.outside (p : Image g k y r) (q : lookup W₀ r w) (u₀ : lookup f y z)
    (o : Outside a) (l : AtPos z i a)
    (high₀ : ∀ m, y = x → mem (zero A) k → lookup t k m → mem m i) : AtPos w i a := by
  rcases pay.column s p q u₀ with ⟨_,t⟩|⟨e,n,_,_,_,_,_,_,_,b,v,_,_,d,_,le₀,sp,_⟩
  · exact (SameTail.forward t).1 _ _ o l
  obtain ⟨_,_,w⟩ := l
  exact (sp.high d v le₀ ⟨high₀ _ e n b,(v.span w).2⟩).mpr ⟨_,_,w⟩

include rs₀ hs₀ ts₀
theorem OrdinaryCopy.sizes_view :
    RowSizes (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ l₃ := by
  rintro v w ⟨k,i,y,a,b,p⟩ q
  have u := sh.map.origin s a
  have t := pay.map.origin s b
  obtain ⟨r,h,g⟩ := dv.sizes p ((pay.ord_copy s t).mp q)
  unfold Blue at h ⊢
  simp_rw [hs₀.at_image s pay.map t,rs₀.at_image s pay.map t,
    kind_image s sh.map sh.lab u,kind_image s pay.map pay.lab t,
    sh.sizes s u,pay.sizes s t,ts₀.coord t]
  exact ⟨r,h,g⟩

include can cut lift rs in
theorem OrdinaryCopy.letters :
    RowLetters (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ := by
  rintro w r w' r' ⟨k,z,y,q,p,c₀⟩ ord qw pr
  have o := (pay.ordinary s p).mp ord
  obtain ⟨_,a₀⟩ := pay.inp.all _ (pay.map.coordinates p).2.1
  obtain ⟨_,d⟩ := sh.inp.all _ (sh.map.coordinates q).2.1
  have orig := pay.map.origin s p
  obtain ⟨l,h,_⟩ := dv.letters c₀ o d a₀
  simp_rw [hs₀.at_image s pay.map orig,rs₀.at_image s pay.map orig,
    pay.sizes s orig,ts₀.coord orig]
  refine ⟨?_,?_,pay.tail s sh dv cut can lift rs p q c₀ o qw pr⟩
  · intro hy i g low out pos
    obtain ⟨t,v⟩ := pay.letter s p pr a₀ pos out.ne
    refine sh.outside s q qw d out (l hy _ _ low out t) ?_
    intro m eq n a
    have e := dv.audience.spine.single c₀ (eq.symm ▸ cut)
    obtain ⟨_,b₀,y₀⟩ := (lift _ _).mp a
    have r₀ := v _ e n b₀
    rwa [(Endpoint.fixed rs.coords.base (.inl (low.down rs.coords.base r₀))).mp y₀]
  intro red a e sz t i m
  refine sh.outside s q qw d (.inr (.inl rfl)) (h red a e sz t i m) ?_
  intro m' eq n aa
  have e₀ := dv.audience.spine.single c₀ (eq.symm ▸ cut)
  subst y
  obtain ⟨_,b₀,y₀⟩ := (lift _ _).mp aa
  have root := dv.bill.end_border s dv.raw dv.rows rs.coords pay.hit pay.lst can
    (pay.lst.at_index b₀).2 y₀
  have hx := dv.rows.1 _ red
  have le₀ := pay.inp.fits _ _ a₀ (pay.sizes_help sz a₀) _ (pay.lst.at_index b₀).2.1
  obtain ⟨_,sz',pos'⟩ := (pay.src.points _ (pay.old pay.map.first)).positive
  obtain rfl := sz'.unique pay.src.words sz
  have pl := SizeAt.place sz ⟨pos',.inr rfl⟩
  have r' : Le m' e := by
    rcases le₀ with l|rfl
    · exact .inl (root.strict s dv.raw dv.bill rs.coords rs.tickets pl (.inl ⟨hx,t⟩) l)
    exact .inr (root.single dv.bill rs.coords (.inl pl) (.inl ⟨hx,t⟩))
  exact r'.up (m.2.ord (rs.ord s)) m.1

#print axioms OrdinaryCopy.letters

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
