import OneYTruth.WeakTR.PortRootBoundary

/-! Separate the last sibling of a prefix as one genuine split of the original state. -/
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

variable (r₀ : AddressMap (zero A) d a b g e h)
include r₀
variable (src : Frame d p₀ f l₀) (ex : Exposed d p₀ l₀ (zero A) m)
    (wd : SiblingWords f g h e f') (lab : SiblingData l₀ g (zero A) m e l₁)
    (ed : SiblingEdges p₀ g h p₁)
    (fin : RowEnd g a e k u) (start : lookup g (pair k (zero A)) v)
include src ex wd lab ed fin start

theorem RowEnd.isolate
    (p : Exact (lookup p₁) u p₂) (z : Exact (lookup f') u W₀)
    (l : Exact (lookup l₁) u l₂) :
    ∃ l', Frame d p₀ f l' ∧ Divide d p₀ f l₀ (zero A) m (zero A) (Diagram d p₀ f l') ∧
      Separate (Image h k) v d p₀ f l' u p₂ W₀ l₂ := by
  have sf := fin.suffix s r₀ start
  have view := sibling_frame s src ex r₀ wd lab ed
  obtain ⟨_,t⟩ := ex.2.1
  obtain ⟨_,_,smaller,mark⟩ := (lab.at_tile s r₀ (r₀.origin s start)
    src.data.single t).resolve_left (fun q => q.1 rfl)
  obtain ⟨_,wr,f₀,div⟩ := single_split s src ex smaller
  refine ⟨_,f₀,div,sf,⟨sf.low,sf.single,fun a => sf.into a,sf.total,fun a b => sf.lt a b,?_⟩,?_,?_⟩
  · intro i w y q
    rw [← p.before _ _ (sf.into q).2,Encodes.eq ed,sibling_iff s src r₀ q]
  · intro i w a q x
    refine l.get.mpr ⟨(sf.into q).2,?_⟩
    obtain ⟨_,_,_,o,⟨rfl,rfl⟩|⟨n,rfl⟩⟩ := wr.get.mp x
    · obtain rfl := sf.single q (r₀.origin s start)
      obtain ⟨rfl,_⟩ := pair_split (src.data.single o t)
      exact mark
    exact ((lab.at_tile s r₀ q src.data.single o).resolve_right (fun t => n t.1)).2
  intro i w x y q t b
  obtain ⟨_,_,word⟩ := src.words.2 _ _ t
  obtain ⟨_,a,_,c⟩ := wd.change s src r₀ q t word
  exact view.full.single a (z.get.mp b).2 ▸ c

theorem RowEnd.sum (upper : Erase p₁ f' l₁ u x) (lower : Erase p₁ f' l₁ v y) :
    ∃ z, Divide d p₀ f l₀ (zero A) m (zero A) z ∧ SumOf y z x := by
  have raw := sibling_frame s src ex r₀ wd lab ed
  have a : mem v u := (fin.before r₀ start).mpr (.inr rfl)
  obtain ⟨_,p,c⟩ := raw.front s (fin.limit r₀)
  obtain rfl := upper.unique p
  have left := lower.frame s raw ((r₀.pos.onto _).mpr ⟨_,start⟩)
  obtain ⟨_,_,_,rfl,b,q,l⟩ := upper
  obtain ⟨_,_,_,rfl,b',q',l'⟩ := lower
  obtain ⟨_,src',m',sep⟩ := fin.isolate s r₀ src ex wd lab ed start b q l
  have ord := (Framed.unpack.mp c).tree.ord
  refine ⟨_,m',sep.sum s (Framed.unpack.mp left) src' (Framed.unpack.mp c) (.inl a) ?_⟩
  exact ⟨fun t => (b.before _ _ (ord.1 _ a _ t)).symm.trans (b'.before _ _ t),
    fun t => (q.before _ _ (ord.1 _ a _ t)).symm.trans (q'.before _ _ t),
    fun t => (l.before _ _ (ord.1 _ a _ t)).symm.trans (l'.before _ _ t)⟩

#print axioms RowEnd.sum

end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
