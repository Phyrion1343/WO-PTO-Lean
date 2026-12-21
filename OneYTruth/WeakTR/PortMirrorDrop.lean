import OneYTruth.WeakTR.PortMirrorCut

/-! Locked first-position payments become resets in the test. -/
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


def MirrorEnd (lib base u v e q w t y : Obj A) :=
  ∃ b r f l, ∃ E : Class₂ A, y = Diagram b r f l ∧ Frame b r f l ∧
    Mirrored E lib base v b r f l e q w t ∧ Suffix E u b e

def MirrorStep (lib base : Obj A) (J : Class₂ A) (u v p f l x y : Obj A) :=
  ∃ e q w t z, y = Diagram e q w t ∧ Le u e ∧ Replaced u v p f l q w t ∧
    MirrorEnd lib base u v e q w t z ∧ J x z

variable (sf : Suffix D u d e) (last₀ : D i z)
    (pack : Mirrored D lib base v d p₀ f l₀ e p₁ f' l₁)
    (src : Frame d p₀ f l₀) (raw : Frame e p₁ f' l₁)
include sf last₀ pack src raw

variable (prefix₀ : Le u e) (host₀ : mem v u) (tip₀ : Bare e p₁ l₁ z)
    {o : Obj A} (free₀ : o ≠ tag₁ A)
include prefix₀ host₀ tip₀ free₀

omit sf prefix₀ host₀ tip₀ free₀ in
theorem Mirrored.unpaid (q : Link f' (tag₁ A) z (zero A)) : ∀ j x, ¬Link f j i x := by
  intro j x l
  obtain ⟨_,p⟩ := pack.all _ (src.inside _ _ _ (pack.ends last₀).1 l)
  have r := pack.send raw last₀ l p
  have a := l.pos src.words
  rcases first_le a.2 a.1 with n|n
  · exact pack.off p ((raw.order s _ _ _ _ _ n q r).resolve_left (SetTree.zero _ _))
  subst j
  exact pack.off p (raw.words.single _ r q)

theorem Mirrored.delete (q : Erase p₁ f' l₁ z y) (J : Class₂ A) (a : Obj A) :
    MirrorStep lib base (RunMove J o a) u v p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  obtain ⟨_,_,_,rfl,w,t,r⟩ := q
  obtain ⟨_,⟨_,_,_,rfl,p,k,l⟩,fr⟩ := src.erase s (sf.into last₀).1
  have n := pack.limit sf last₀ raw prefix₀
  have m := member_ord raw.tree.ord tip₀.1.1
  have h := pack.bare sf last₀ tip₀ src raw (fun _ _ b a => pack.climb s sf last₀ src raw b a)
  refine ⟨_,_,_,_,_,rfl,n,⟨fun _ _ b => w.before _ _ (n.down m b),
    fun _ b _ => t.before _ _ (n.down m b),fun _ b _ _ => r.before _ _ (n.down m b),?_⟩,
    ⟨_,_,_,_,_,rfl,Framed.unpack.mp fr,pack.cut s sf last₀ src raw p k w t ?_,
      sf.shorter s last₀ src.tree.ord raw.tree.ord⟩,
    RunMove.unpack.mpr ⟨fr,src,.inr ⟨_,h,fun b => free₀ b.1,.inl
      (.inl ⟨_,_,_,rfl,p,k,l⟩)⟩⟩⟩
  · rintro _ ⟨_,b⟩
    exact ⟨_,(r.before _ _ (n.down m host₀)).mpr b⟩
  rintro _ _ _ ⟨b,x⟩ c
  exact r.get.mpr ⟨(sf.lt x last₀).mp b,pack.label x (l.get.mp c).2⟩

theorem Mirrored.reset (q : Delta p₁ f' l₁ z m y) (ord : IsOrd m)
    (no : Link f' (tag₁ A) z (zero A)) (J : Class₂ A) (a : Obj A) :
    MirrorStep lib base (RunMove J o a) u v p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  obtain ⟨_,_,_,rfl,w,t,r⟩ := q
  obtain ⟨_,⟨_,_,_,rfl,p,k,l⟩,fr⟩ := src.delta s (sf.into last₀).1 m
  have n := pack.limit sf last₀ raw prefix₀
  have b := member_ord raw.tree.ord tip₀.1.1
  have h := pack.bare sf last₀ tip₀ src raw (fun _ _ b a => pack.climb s sf last₀ src raw b a)
  refine ⟨_,_,_,_,_,rfl,n,pack.replaced_delta sf last₀ raw n b host₀ w t r,
    ⟨_,_,_,_,_,rfl,Framed.unpack.mp fr,pack.cut s sf last₀ src raw p k w t ?_,
      sf.shorter s last₀ src.tree.ord raw.tree.ord⟩,
    RunMove.unpack.mpr ⟨fr,src,.inr ⟨_,h,fun b => free₀ b.1,.inl
      (.inr (.inr (.inr ⟨.inl ⟨free₀,pack.unpaid s last₀ src raw no⟩,_,ord,_,_,_,rfl,p,k,l⟩)))⟩⟩⟩
  rintro _ _ _ ⟨c,x⟩ d
  obtain ⟨_,_,q,u⟩ := ((Exact.get l).mp d).2
  refine (Exact.get r).mpr ⟨(sf.lt x last₀).mp c,_,_,pack.label x q,?_⟩
  rwa [pack.lookup_at sf last₀ src.tree.ord x host₀]

#print axioms Mirrored.reset
#print axioms Mirrored.delete

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
