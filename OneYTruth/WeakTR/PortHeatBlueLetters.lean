import OneYTruth.WeakTR.PortHeatPrivate

/-! Persistence of local letters, red padding and the foreign private tables through simultaneous heat. -/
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

variable (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
include hot

variable (tab : Reticket F f l₀ r x h reds r' m₀ tickets W₀ tickets' Θ₀ cap)
include tab
variable (hs₀ : RepSet h homes homes') (rs₀ : RepSet h reds reds')
    (tgt : Frame d' p₂ W₀ l₂) (new : TicketRows op cost k₀ b d' p₂ W₀ l₂ homes' reds' tickets' Θ₀ cap)
    (sh : Burn e p₁ f' l₁ v x' r' c b' g' h' e' p₃ W₁ l₃)
    (dv : Display op cost k₀ D b bound Θ₀ cap d p₀ f l₀ homes reds tickets e p₁ f' l₁)
    (cut : D x' x) (last₀ : D v u) (nr : ¬mem x reds)
    (pivot : Pivot b homes tickets f x r r' i₀ z₀)
    (bank₀ : Bank op Θ₁ b cap) (next₀ : Register.Later Θ₀ Θ₁)
    (plan : Planned F op b d f l₀ homes reds tickets Θ₀ cap x r r' m₀)
include dv nr

omit hot tab dv nr in
theorem Burn.all_real (hot : Burn d p₀ f l₀ u x r c a' g h d' p₂ W₀ l₂)
    (p : Image h k x w) (nk : mem (zero A) k) (l : lookup W₀ w t) :
    ∀ i z, AtPos t i z → ∃ u, z = Addr u := by
  obtain ⟨_,_,wd⟩ := hot.tab.words.2 _ _ l
  have n := ((hot.map.eq _ _ _).mp p).1
  obtain ⟨_,h₁⟩ := precedes (n.up (omega_ord _) hot.map.copies) nk
  obtain ⟨_,a⟩ := hot.map.full (.inl (n.down hot.map.count h₁.1)) hot.map.first
  obtain ⟨_,m⟩ := plus s hot.ord (member_ord (hot.count p) h₁.1)
  obtain ⟨sz,own⟩ := hot.head s p h₁ a m
  intro i z u
  have q := (own i _).mpr ⟨(HasPlace.span ⟨_,_,l,u⟩ hot.tab.words sz),rfl⟩
  exact ⟨_,wd.unique u ((Link.address hot.tab.words l).mp q)⟩

include sh hs₀ rs₀ cut bank₀
theorem Burn.blue_letters :
    RowLetters (Twin D g' g) b bound homes' reds' tickets' W₀ l₂ W₁ := by
  rintro i w a' b' ⟨k,j,y,q,p,t⟩ ord l d
  have r₀ := hot.map.origin s p
  have o := (hot.ord_copy s r₀).mp ord
  simp_rw [hs₀.at_image s hot.map r₀,rs₀.at_image s hot.map r₀]
  by_cases pl : k = zero A ∨ y ≠ x
  case neg =>
    obtain rfl := Classical.byContradiction (fun h : y ≠ x => pl (.inr h))
    have nk := (at_zero (hot.count r₀)).resolve_left (fun e => pl (.inl e.symm))
    have real := hot.all_real s r₀ nk d
    refine ⟨?_,fun red => (nr red).elim,fun _ => ⟨?_,?_⟩⟩
    · intro _ i z _ out₀ a
      obtain ⟨_,h⟩ := real _ _ a
      exact (out₀.ne _ h).elim
    · intro i z out₀ a
      obtain ⟨_,h⟩ := real _ _ a
      exact (out₀.ne _ h).elim
    intro m k t a h
    obtain ⟨_,_,p⟩ := hot.tab.words.2 _ _ d
    obtain ⟨_,e⟩ := real _ _ ⟨_,_,h,(p.limits h).2.1,.inr rfl⟩
    exact (private_ne _ _ _ e).elim
  obtain ⟨_,u⟩ := hot.src.word (hot.member r₀)
  obtain ⟨_,v⟩ := sh.src.word (dv.audience.spine.ends t).1
  obtain ⟨low,pad,tail⟩ := dv.letters t o v u
  have pl' : k = zero A ∨ j ≠ x' := pl.imp_right
    (fun n e => n (dv.audience.spine.single t (e.symm ▸ cut)))
  have left := (sh.tails s q pl' v l).2
  have right := (hot.tails s p pl u d).1
  refine ⟨fun hy i z e o₀ m => left.1 _ _ o₀ (low hy _ _ e o₀ (right.1 _ _ o₀ m)),
    ?_,fun no => (left.trans (tail no)).trans right⟩
  intro red a e sz c i h
  have off := fun cy => dv.cone_clean s hot.fire nr (hot.member r₀) cy red
  have old := (hot.off_size s r₀ o off).mp sz
  obtain ⟨_,src,pos⟩ := (hot.src.points _ (hot.member r₀)).positive
  obtain rfl := src.unique hot.src.words old
  have b := (hot.coord_same s tab dv.rows dv.bill bank₀ r₀ (dv.rows.1 _ red)
    (.inr ⟨off,rfl⟩) (SizeAt.place sz ⟨pos,.inr rfl⟩) (.inl off)).mp c
  exact left.1 _ _ (.inr (.inl rfl)) (pad red _ _ old b _ h)

#print axioms Burn.blue_letters

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
