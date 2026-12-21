import OneYTruth.WeakTR.PortWakeBind

/-! §6.3. The absolute placement of the new head and the real columns paid for by it. -/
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

structure Woken (k : ℕ) (d p f l u h b e c w chips tip q v m g d' p' f' l' : Obj A) : Prop where
  src : Frame d p f l
  old : lookup f u h
  full : Word (zero A) b h
  le : Le e b
  head : Uniform (zero A) e (formal A) w
  cfg : Formed k e c w chips tip q v m
  add : SumScale u (slot A (length k)) g d'
  edges : GraftEdges p q u g p'
  labels : GraftData l m u g d' l'
  words : GraftWords f v u g e h d' f'

variable (wk : Woken k₀ d p₀ f l₀ u h b e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Woken.last : mem u d := wk.src.full.domain wk.old

theorem Woken.first : Offset g (zero A) u :=
  wk.add.first (wk.cfg.words.total.domain wk.cfg.root)

theorem Woken.at_root : mem u d' := (wk.add.bound wk.first).2.2

theorem Woken.parent (m : Offset g i j) (n : Offset g v x) (q : lookup p₁ i v) :
    lookup p₂ j x := by
  rw [Encodes.eq wk.edges]
  exact .inr ⟨_,m,.inr ⟨_,q,n⟩⟩

theorem Woken.mark (m : Offset g i j) (q : lookup l₁ i v) : lookup l₂ j v :=
  (Exact.get wk.labels).mpr ⟨(wk.add.bound m).2.2,.inr ⟨_,m,q⟩⟩

theorem Woken.normal : Kind l₂ u (normal A) :=
  ⟨_,wk.mark wk.first (Exists.choose_spec wk.cfg.normal)⟩

theorem Woken.clean (m : Offset g i j) : MarkAt l₂ j (zero A) :=
  ⟨_,wk.mark m (Exists.choose_spec (wk.cfg.empty (wk.add.bound m).1))⟩
end

omit [Nonempty N] [Nonempty R] in
theorem Woken.keep : Preserved p₀ f l₀ u p₂ f' l₂ :=
  graft_preserved s wk.add wk.edges wk.labels wk.words

omit [Nonempty N] [Nonempty R] in
theorem Woken.bottom : lookup p₂ u x ↔ lookup p₀ u x := by
  rw [graft_parent s wk.add (numeral_ord _ _) wk.edges wk.first]
  have n : RootAt p₁ (zero A) := (wk.cfg.parent.preorder s).empty
    (wk.cfg.words.total.domain wk.cfg.root)
  exact ⟨fun t => (t.resolve_right (fun ⟨_,p,_⟩ => n _ p)).2,fun t => .inl ⟨n,t⟩⟩

omit [Nonempty N] [Nonempty R] in
theorem Woken.bind (m : Offset g i j) (a : lookup W₁ i v) (b : lookup f' j z) :
    Bind (Offset g) e v h z := by
  have sf := offset_suffix s wk.add
  obtain ⟨_,_,r,t,c⟩ := ((Exact.get wk.words).mp b).2.resolve_left (fun q => sf.lower m q.1)
  obtain rfl := sf.injective (numeral_ord _ _) m r
  obtain rfl := wk.cfg.words.unique a t
  exact c

theorem Woken.kept (t : lookup f' u z) :
    Word (zero A) e z ∧ Restrict h (zero A) e z :=
  Bind.keeps_head s wk.head wk.cfg.pos (wk.bind s wk.first wk.cfg.root t) wk.full wk.le

theorem Woken.real_part (m : Offset g i j) (n : i ≠ zero A) (q : lookup f' j z) :
    ∃ r, Uniform (zero A) r (Addr u) z ∧ mem (zero A) r ∧ Le r c := by
  obtain ⟨v,t⟩ := (wk.cfg.words.total.2 _ (wk.add.bound m).1).exists
  obtain ⟨r,un,a,l⟩ := wk.cfg.columns.rest _ _ t n
  exact ⟨r,Bind.real_letter s un a (wk.bind s m t q) wk.first (offset_suffix s wk.add).single,a,l⟩

#print axioms Woken.kept
#print axioms Woken.real_part

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
