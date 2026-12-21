import OneYTruth.WeakTR.PortSiblingOrder

/-! The words of sibling copies, including the copy at index zero. -/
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


def SiblingWord (f g h v z : Obj A) :=
  ∃ k i w, lookup g (pair k i) v ∧ lookup f i w ∧ Transport Eq (Image h k) w z

def SiblingWords (f g h e f' : Obj A) := Exact (SiblingWord f g h) e f'

theorem siblingWord_def (f₀ : Shown B Γ p) (g₀ : Shown B Γ q) (h₀ : Shown B Γ l) (v₀ : Shown B Γ α) (z₀ : Shown B Γ β) :
    Defined B Γ (fun τ => SiblingWord (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    exact (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans m3)).ground B)).entry ((h1.comp ((m2.trans m3).ground B)).pair (h2.comp (m3.ground B))) (v₀.comp ((m1.trans (m2.trans m3)).ground B))))
      (Defined.and (Defined.arithmetic s ((f₀.comp ((m1.trans (m2.trans m3)).ground B)).entry (h2.comp (m3.ground B)) h3))
      (shift_low s (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h1.comp ((m2.trans m3).ground B)) h3 (z₀.comp ((m1.trans (m2.trans m3)).ground B))))))

theorem siblingWords_def (f₀ : Shown B Γ p) (g₀ : Shown B Γ q) (h₀ : Shown B Γ l) (e₀ : Shown B Γ α) (w₀ : Shown B Γ β) :
    Defined B Γ (fun τ => SiblingWords (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    exact (Defined.iff (Defined.arithmetic s (h1.mem (w₀.comp (m1.ground B))))
      (by
        refine exObj s ?_
        intro X2 C2 π2 m2 v2 h2
        refine exObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact (Defined.and (Defined.arithmetic s ((h1.comp ((m2.trans m3).ground B)).eq ((h2.comp (m3.ground B)).pair h3)))
          (Defined.and (Defined.arithmetic s ((h2.comp (m3.ground B)).mem (e₀.comp ((m1.trans (m2.trans m3)).ground B))))
          (siblingWord_def s (f₀.comp ((m1.trans (m2.trans m3)).ground B)) (g₀.comp ((m1.trans (m2.trans m3)).ground B)) (h₀.comp ((m1.trans (m2.trans m3)).ground B)) (h2.comp (m3.ground B)) h3))))))


variable (frm : Frame d p₀ f l₀) (r₀ : AddressMap x d a b g e h)
include frm r₀

theorem Frame.shift (n : Le k a) (p : lookup f i w) (q : Word (zero A) c w) :
    ∃ z, Word (zero A) c z ∧ Transport Eq (Image h k) w z := by
  have y := unchanged q.finish
  obtain ⟨_,v,t⟩ := transport s (D:=Eq) (fun x y => Defined.arithmetic s (x.eq y))
    (image_low s h k) y.single (r₀.single _) q
  refine ⟨_,t.word q v y (r₀.single _) ?_,t⟩
  intro a b z u
  have m : Link f b i z := ⟨_,p,_,_,u,(q.limits u).2.1,.inr rfl⟩
  exact r₀.full n (frm.tree.ord.1 _ (frm.full.domain p) _ (frm.prior _ _ _ m).2)

theorem sibling_maps : MapOn (SiblingWord f g h) e := by
  intro v m
  obtain ⟨_,p⟩ := (r₀.pos.onto _).mp m
  obtain ⟨_,_,rfl,n,l,_⟩ := (r₀.tiles _).mp (r₀.pos.domain.domain p)
  obtain ⟨w,q⟩ := frm.word l
  obtain ⟨_,_,r⟩ := frm.words.2 _ _ q
  obtain ⟨_,_,t⟩ := frm.shift s r₀ n q r
  refine ⟨_,⟨_,_,_,p,q,t⟩,?_⟩
  rintro _ ⟨_,_,_,a,b,c⟩
  obtain ⟨rfl,rfl⟩ := pair_split (r₀.pos.injective r₀.order p a)
  obtain rfl := frm.full.single q b
  exact moved_unique c t

theorem sibling_words : ∃ f', SiblingWords f g h e f' := by
  have w : WRel (SiblingWord f g h) :=
    fun v z => siblingWord_def s (.const _ _) (.const _ _) (.const _ _) v z
  obtain ⟨_,_,q⟩ := graph s (D:=SiblingWord f g h) w
    (finite_num s r₀.size) (sibling_maps s frm r₀)
  exact ⟨_,q⟩

variable (wd : SiblingWords f g h e f')
include wd

theorem SiblingWords.change (q : Image h k i v) (p : lookup f i w) (l : Word (zero A) c w) :
    ∃ z, lookup f' v z ∧ Word (zero A) c z ∧ Transport Eq (Image h k) w z := by
  obtain ⟨j,r,t⟩ := r₀.canonical s q
  obtain ⟨z,o,u⟩ := frm.shift s r₀ (r₀.coordinates r).1 p l
  refine ⟨_,(Exact.get wd).mpr ⟨r₀.bound s q,_,_,_,r,p,u⟩,o,?_⟩
  rcases t with rfl|n
  · exact u
  have fixed {j} (t : Le j a) : Transport Eq (Image h j) w w := by
    apply unchanged_word l (r₀.single _)
    intro a b x y
    exact r₀.fixed t ((member_ord r₀.ord r₀.first).1 _ n _
      (frm.prior _ _ _ ⟨_,p,_,_,y,(l.limits y).2.1,.inr rfl⟩).2)
  obtain rfl := moved_unique u (fixed (r₀.coordinates r).1)
  exact fixed ((r₀.eq _ _ _).mp q).1

#print axioms SiblingWords.change
#print axioms siblingWords_def
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
