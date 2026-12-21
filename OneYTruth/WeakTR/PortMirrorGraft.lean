import OneYTruth.WeakTR.PortMirrorHost

/-! Realizing an arity-one private call from an actual attachment. -/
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
theorem Reflects.guards (rel : Reflects D lib base w z)
    (q : Guards z) (ini : Initial w) : Guards w := by
  refine ⟨ini,?_⟩
  intro i m k t r l
  rcases rel _ _ _ l.1 with ⟨_,_,h,_⟩|⟨_,_,_,h⟩|⟨h,_⟩|⟨_,_,_,_,_,v⟩
  · exact (private_ne _ _ _ h).elim
  · exact q.2 _ _ _ _ _ ⟨h,l.2⟩
  · exact (private_outer _ _ _ h).elim
  exact v.1

variable {host l₄ : Obj A}
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
    (sf : Suffix D b d d') (end₀ : D u u') (lim : Le b d') (before : mem host b)
    (tip : Bare d' p₁ l₁ u') (root₀ : ¬ Kind l₁ (zero A) (normal A))
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
include src raw col sf end₀ lim before tip root₀ cl nums

theorem Mirrored.call (rt : Grafted L u' p₁ f' l₁ r p₄ l₄ e' p₃ W₁ l₃)
    (tm : Template a r p₄ W₂ l₄) (issuer : lookup f u h)
    (guard : Guards h) (read : MayRead f' l₁ u' j)
    (tender : PrivateAt h j a (Diagram r p₄ W₂ l₄))
    (match₀ : ∀ g e, SumScale u r g e → Single (Joined D (Offset g) L u) →
      ∀ i v w y z, L i v → lookup W₂ i w → lookup W₁ v z → Bind (Offset g) a w h y →
        ∃ m, Word (zero A) m y ∧ Word (zero A) m z ∧
          Reflects (Joined D (Offset g) L u) lib base y z) (J : Class₂ A) :
    MirrorStep lib base (Test J (tag₁ A)) b host p₁ f' l₁ (Diagram d p₀ f l₀)
      (Diagram e' p₃ W₁ l₃) := by
  have ask : Tender (prior J (tag₁ A)) (tag₁ A) h j a (Diagram r p₄ W₂ l₄) := .inl tender
  have n := (sf.into end₀).1
  have m := (sf.into end₀).2
  have bare := col.bare sf end₀ tip src raw (fun _ _ p x => col.climb s sf end₀ src raw p x)
  obtain ⟨_,len,w⟩ := src.words.2 _ _ issuer
  have k : Le a len := .inl (Le.down (ask.position w).2 w.finish ask.bound)
  obtain ⟨_,ins⟩ := install s src n tm cl nums issuer w k
  have step := ins
  obtain ⟨_,_,_,_,g,e,_,p₂,W₀,l₂,eq,_,t₀,issuer',rfl,ed,lab,wd⟩ := ins
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  obtain rfl := src.full.single issuer issuer'
  have sm := scale_iff.mp t₀
  have tab := graft_tables s src n tm sm ed lab wd w k
  have u₁ := sf.above end₀ (lim.ord raw.tree.ord) raw.tree.ord
  have tree := tm.2.2.1.tree
  have sf' := sf.joined s end₀ src.tree.ord raw.tree.ord (offset_suffix s sm)
    rt.suffix tree.ord sm.start rt.bound sm.ord rt.frame.tree.ord u₁
  have hook := col.join_hooks s src end₀ tree sm ed lab wd rt sf'.single
  have rel : Mirrored (Joined D (Offset g) L u) lib base host e p₂ W₀ l₂ e' p₃ W₁ l₃ := by
    refine sf'.mirror hook before (lim.ord raw.tree.ord)
      (fun _ _ _ p a => col.join_label s end₀ tree sm ed lab wd rt p a) ?_
    rintro i v y z (⟨l,t⟩|⟨_,t,q⟩) a b
    · exact col.join_old src end₀ (.inl l) t (((graft_preserved s sm ed lab wd).word l).mp a)
        ((rt.same.word ((sf.lt t end₀).mp l)).mp b)
    obtain ⟨_,x,o⟩ := wd.at_offset s sm tree.ord t a
    exact match₀ _ _ sm sf'.single _ _ _ _ _ q x b o
  have zero₀ := Le.up (at_zero (member_ord (lim.ord raw.tree.ord) before)).symm
    (lim.ord raw.tree.ord) before
  have v := rel.frame s tab rt.frame (sf'.no_host (lim.ord raw.tree.ord) before) (by
    rintro ⟨_,z⟩
    exact root₀ ⟨_,(rt.same.label (u₁.down (member_ord raw.tree.ord m) zero₀)).mp z⟩)
  exact ⟨_,_,_,_,_,rfl,u₁.chain rt.bound rt.frame.tree.ord,
    rt.same.replaced_before u₁ (member_ord raw.tree.ord m) before,
    ⟨_,_,_,_,_,rfl,v,rel,sf'⟩,RunMove.unpack.mpr ⟨Framed.unpack.mpr v,src,
      .inr ⟨_,bare,fun e => tag₀₁ A e.1,.inr ⟨.inl rfl,_,_,_,_,issuer,guard,
        col.may src raw end₀ read,ask,step⟩⟩⟩⟩

#print axioms Mirrored.call

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
