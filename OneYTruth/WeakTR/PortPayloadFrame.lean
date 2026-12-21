import OneYTruth.WeakTR.PortPayload

/-! §6.1. Reconstruct a frame from its raw diagram, including blue chips and one-place exits. -/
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
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)

variable (tab : Tables e p₁ f' l₁) (au : Audience k₀ D reds e p₁ l₁ d p₀ f l₀)
    (line : RowLinks D b homes tickets f l₀ f')

variable (szs : RowSizes D b bound homes reds tickets f l₀ f' l₁)
    (ob : IsOrd bound) (large : mem cap bound) (positive : mem (zero A) b)

variable (st : Staff k₀ d p₀ f l₀ reds)
    (showP : Payload D bound reds p₀ l₀ f' l₁)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem owned_admitted (o : IsOrd r) (p : Owned f' i u r)
    (a : mem u i) (q : Trace (lookup p₁) i u) (k : Capacity f' l₁ u c)
    (l : Le r c) (oc : IsOrd c) (t : Point (lookup p₁) e f' l₁ i) :
    Admitted e p₁ f' l₁ i := by
  refine ⟨t,?_⟩
  intro j v x
  obtain ⟨b,rfl⟩ := (p _ _).mp x
  refine ⟨a,?_,q,_,k,Le.chain b.2 l oc⟩
  intro z n m
  exact .edge ((p _ _).mpr ⟨⟨n,.inl (Le.down b.2 o m)⟩,rfl⟩)

include src tab au szs showP

theorem Payload.packet (t : D i v) (big : mem (tag₁ A) bound) (o : IsOrd bound)
    (p : Belongs (lookup p₀) l₀ v x) : Admitted e p₁ f' l₁ i := by
  have h := Belongs.before src.tree (au.spine.ends t).2 p
  have dom := src.tree.ord.1 _ (au.spine.ends t).2 _ h
  obtain ⟨_,r⟩ := au.ordinary src dom (.inl p.owner)
  have a := (au.spine.lt r t).mpr h
  have q := au.spine.down s tab.tree src.tree t r (Belongs.route p)
  obtain ⟨_,k⟩ : ∃ k, Kind l₀ v k := by
    rcases p.chip with l|l <;> exact ⟨_,l⟩
  obtain ⟨y,z⟩ := showP.1 t r p k
  by_cases m : mem x reds
  · obtain ⟨a₀,b₀,c₀⟩ := y m
    exact owned_admitted o c₀ a q (.inr ((szs r (.inl p.owner)).1 m))
      (.inr rfl) o (.inr (.inl ⟨a₀,_,b₀,big⟩))
  obtain ⟨k',_,b₀,c₀,o'⟩ := z m
  refine owned_admitted b₀.1 o' a q (.inl ⟨szs.normal r p.owner m,b₀⟩)
    (.inr rfl) b₀.1 (.inr (.inr (.inl ⟨_,_,?_,b₀,c₀,o'⟩)))
  rcases p with ⟨a₀,b⟩|⟨a₀,b⟩
  · obtain rfl := k.unique src.data.single a₀
    exact .inl ⟨k',(au.edge tab t r).mp b.1,szs.normal r b.2 m⟩
  obtain rfl := k.unique src.data.single a₀
  exact .inr ⟨k',showP.viaG tab au szs t r b m⟩

include st

theorem Payload.exit (t : D i v) (a : Exit (lookup p₀) d f l₀ v) :
    Admitted e p₁ f' l₁ i := by
  obtain ⟨k,l,leaf,_,x,p,r⟩ := a
  have link := (r _ _).mpr ⟨⟨z_one A,.inr rfl⟩,rfl⟩
  have lt := (src.prior _ _ _ link).2
  obtain ⟨_,q⟩ := au.ordinary src (src.inside _ _ _ (au.spine.ends t).2 link) (.inl p.owner)
  have n := au.no_red_exit src st t p
  obtain ⟨c,z,w⟩ := showP.2 t q p k
  obtain ⟨_,e₀,y,b⟩ := p
  obtain ⟨_,h,u⟩ := (au.spine.parent t).mp e₀
  have path := au.spine.down s tab.tree src.tree t q (src.path _ _ _ link)
  have pt : Point (lookup p₁) e f' l₁ i := by
    refine .inr (.inr (.inr ⟨c,au.label t l,?_,z,_,⟨_,h,
      ((showP.1 u q (.inr ⟨y,b⟩) y).2 n).1,showP.viaG tab au szs u q b n⟩,w⟩))
    intro j a r
    obtain ⟨_,v⟩ := au.spine.all _ a
    exact leaf _ (au.spine.ends v).2 ((au.edge tab v t).mpr r)
  have norm := szs.normal q (ViaT.owner ⟨_,e₀,y,b⟩) n
  obtain ⟨_,v⟩ := (tab.full.2 _ (au.spine.ends q).1).exists
  obtain ⟨_,_,len⟩ := tab.words.2 _ _ v
  obtain ⟨_,o,a⟩ := ordinal_next len.finish
  have pos := Le.up (at_zero len.finish).symm o a.1
  exact owned_admitted (numeral_ord _ _) w ((au.spine.lt q t).mpr lt) path
    (.inl ⟨norm,o,_,⟨_,v,len⟩,a⟩) (first_le o pos) o pt

include line rows bill bank₀ next₀ ob large positive

theorem Payload.frame : Frame e p₁ f' l₁ := by
  apply admitted_frame tab
  intro i n
  obtain ⟨v,t⟩ := au.spine.all i n
  rcases src.points _ (au.spine.ends t).2 with ⟨p,_⟩|⟨p,_⟩|⟨_,_,p,_⟩|p
  · exact line.admitted s src rows bill bank₀ next₀ tab au szs ob large positive t (.inl p)
  · exact line.admitted s src rows bill bank₀ next₀ tab au szs ob large positive t (.inr p)
  · exact showP.packet s src tab au szs t
      (ob.1 _ large _ ((first_le bank₀.base positive).up bank₀.cap bank₀.start)) ob p
  exact showP.exit s src tab au szs st t p

#print axioms Payload.frame

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
