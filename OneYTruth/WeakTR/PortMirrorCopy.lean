import OneYTruth.WeakTR.PortMirrorFire

/-! Ordinary copying fixes the external root, even while internal addresses change. -/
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


section
variable (lg : AddressMap x' u' a b' g' e' h')
include lg
omit [Nonempty R] in
theorem AddressMap.no_zero (l : mem (zero A) x') (p : Image h' k i (zero A)) :
    i = zero A := by
  have t := ((lg.eq _ _ _).mp p).1
  rcases at_zero (member_ord lg.ord ((lg.eq _ _ _).mp p).2.1) with m|m
  · exact m.symm
  exact (SetTree.zero _ _ (lg.increasing s (lg.fixed t l) p m)).elim

omit [Nonempty R] in
theorem AddressMap.off (l : mem (zero A) x') (m : OffRoot D) :
    OffRoot (Twin D g g') := by
  rintro i j ⟨_,_,_,_,r,h⟩ rfl
  exact m h (lg.no_zero s l (lg.origin s r))

end

variable (sm : AddressMap x u a b g e h) (lg : AddressMap x' u' a b' g' e' h')
    (win : BlockMap D x u x' u')
include sm lg win
variable {host : Obj A} (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
include src raw col


omit sm src raw in
omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Mirrored.above : mem (zero A) x' := by
  exact (at_zero (member_ord lg.ord lg.first)).resolve_left
    (fun e => col.off win.cut e.symm)

omit src [Nonempty R] in
theorem Mirrored.square (r : Le j u') (n : Le k a) (p : lookup f' j y)
    (o : CutsMap L c m) (st : StillBelow L w) :
    ReflectMotion D (Image h k) (Image h' k) (Twin D g g') L c m w y := by
  have z := (at_zero (member_ord lg.ord lg.first)).resolve_left
    (fun e => col.off win.cut e.symm)
  refine ⟨o,st,sm.single k,lg.single k,lg.fixed n z,?_,?_,
    fun _ _ _ _ v q u => Twin.copy s sm lg win v q u⟩
  · rintro i j t rfl
    exact lg.no_zero s z t
  intro a b x t
  obtain ⟨_,_,q⟩ := raw.words.2 _ _ p
  have m : Link f' b j x := ⟨_,p,_,_,t,(q.limits t).2.1,.inr rfl⟩
  exact lg.full n (r.down lg.ord (raw.prior _ _ _ m).2)

theorem Mirrored.motion (l : Le i u) (r : Le j u') (n : Le k a) (p : D i j)
    (v : lookup f i w) (v' : lookup f' j w')
    (o : CutsMap L c m) (st : StillBelow L w)
    (len : Word (zero A) c w) (rel : WRel L)
    (q : Transport L (Image h k) w y) (q' : Transport L (Image h' k) w' z) :
    Word (zero A) m y ∧ Word (zero A) m z ∧ Reflects (Twin D g g') lib base y z := by
  obtain ⟨_,f₀,g₀,a₀⟩ := col.word p v v'
  obtain rfl := word_length f₀ len
  have sq := col.square s sm lg win raw r n v' o st
  have on₀ : OnLetters (Image h k) w := by
    intro a b x t
    have m : Link f b i x := ⟨_,v,_,_,t,(f₀.limits t).2.1,.inr rfl⟩
    exact sm.full n (l.down sm.ord (src.prior _ _ _ m).2)
  obtain ⟨_,fy,ty⟩ := transport s rel (image_low s h k) o.single (sm.single _) f₀
  obtain ⟨_,fz,tz⟩ := transport s rel (image_low s h' k) o.single (lg.single _) g₀
  obtain rfl := moved_unique ty q
  obtain rfl := moved_unique tz q'
  have m₀ := q.word f₀ fy o sq.left on₀
  have m₁ := q'.word g₀ fz o sq.right sq.onRaw
  exact ⟨m₀,m₁,Reflects.motion a₀ sq f₀ g₀ m₀ m₁ q q'⟩

#print axioms Mirrored.motion

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
