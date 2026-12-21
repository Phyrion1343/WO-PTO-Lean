import OneYTruth.WeakTR.PortMirrorSide

/-! The next payment to R uses today's uncompressed tail and today's retained prefix. -/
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

variable {host l₄ : Obj A}
variable (src : Frame d p₀ f l₀) (raw : Frame d' p₁ f' l₁)
    (col : Mirrored D lib base host d p₀ f l₀ d' p₁ f' l₁)
    (sf : Suffix D b d d') (end₀ : D u u') (lim : Le b d') (before : mem host b)
    (tip : Bare d' p₁ l₁ u') (root₀ : ¬ Kind l₁ (zero A) (normal A))
    (cl : SetTree.Closed scene) (nums : mem (omega A) scene)
include src raw col sf end₀ lim before tip root₀ cl nums


theorem Mirrored.issue {D₁ : Class₂ A} (view : Framed y)
    (tab : Archive base good key lib) (issuer : lookup f' u' h')
    (pay : CanPay f' l₁ u' j) (p : Link f' j u' (zero A)) (lt : mem (tag₁ A) j)
    (is : Issued K D₁ f' u' (zero A) j W₀ y a W₁ z)
    (cert : Certified J lib base a z) (saved : mem z good) (sv : SimpleRecord base z)
    (stars : Based z) (new : Installed p₁ f' l₁ u' a y z) :
    MirrorStep lib base (Test J (tag₁ A)) b host p₁ f' l₁ (Diagram d p₀ f l₀) y := by
  have o := cert.word.1
  have q := (Link.address raw.words issuer).mp p
  obtain ⟨h,l⟩ := src.word (col.ends end₀).1
  obtain ⟨_,a₀,a₁,rel⟩ := col.word end₀ l issuer
  have ne : j ≠ tag₁ A := fun e => SetTree.irrefl _ (e ▸ lt)
  obtain ⟨m,_,_,part,seg⟩ := Reflects.focus rel a₀ a₁ q col.off ne
  obtain ⟨_,rq,wa⟩ := seg.root o tab part q issuer raw.words saved is
  obtain ⟨_,_,_,_,_,_,cut,_⟩ := is
  have av : Le a _ := .inl (Le.down (seg.2.2.2.name part.2 q) seg.1 cut.1)
  have ak : Le a _ := .inl (part.2.2.down (seg.2.2.1.ord o) cut.1)
  obtain ⟨_,_,x⟩ := id q
  have n : Le a _ := .inl ((a₁.span x).2.down a₁.finish cut.1)
  obtain ⟨e',p₃,F₁,l₃,r,p₄,W₂,l₄,L,rfl,rfl,same,sf₀,att,lab,cop,root⟩ := new.state
  obtain ⟨_,_,_,_,_,eq,frm,orig,lock,_⟩ := sv.1
  obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj eq
  have rt := Grafted.of_full (Framed.unpack.mp view) same sf₀ att lab frm.tree
    sv.1.rooted (frm.full.domain orig) (member_ord raw.tree.ord (col.ends end₀).2)
  obtain ⟨new,wrapped⟩ := wrapA s wa sv.1 (SimpleState.at_diagram.mp sv.2.2.2)
    (Scope.at_diagram.mp sv.2.2.1) (Labelled.unpack.mp sv.2.1) lib
  have ask : PrivateAt h j m (Diagram r p₄ new l₄) :=
    ⟨_,rq,_,.inr (.inl ⟨_,_,_,rfl,wa,cert.proper,table_ceiling tab saved wa cert.proper,
      sv.1,wrapped.make⟩)⟩
  have guard := (raw.realFirst s issuer p).guards a₁ (raw.initial s issuer)
  refine col.call s src raw sf end₀ lim before tip root₀ cl nums rt wrapped.1 l
    (Reflects.guards rel guard (src.initial s l))
    (pay.resolve_right (fun e => ne e.2)) ask ?_ J
  intro g e sm _ i v w y z b₀ p₀' r b₁
  by_cases ix : i = zero A
  · subst i
    obtain ⟨_,seal₀,len⟩ := (wrapped.2 _ _ _ orig p₀').resolve_right (fun h => h.1 rfl)
    obtain ⟨_,_,_,h₀⟩ := col.join_old (K:=Offset g) (L:=L) src end₀ (.inr rfl) end₀ l issuer
    exact ⟨_,Mirrored.new_root s wa h₀ seg a₀ a₁ n ak av seal₀ len b₁ lock
      (root _ _ _ _ _ b₀ orig lock.1 issuer r)⟩
  obtain ⟨_,b⟩ := frm.word (sf₀.into b₀).1
  have z₀ := (at_zero (member_ord raw.tree.ord (col.ends end₀).2)).resolve_left
    (fun e => col.off end₀ e.symm)
  obtain ⟨alp,_,len,len',cov⟩ := wrapped.nonroot s sv stars sf₀ (sf₀.away z₀) o b p₀' ix
    (cop _ _ _ _ b₀ ix b r)
  have tr := alp.plain b₁
  exact ⟨_,Transport.retains s tr len (offset_low s _) (offset_suffix s sm).single
    (graft_defined wrapped.1 sm p₀'),len',Reflects.rename cov tr (fun _ _ _ p q => .inr ⟨_,p,q⟩)⟩

#print axioms Mirrored.issue

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
