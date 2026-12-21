import OneYTruth.WeakTR.PortWakeTables

/-! §6.3. Verify the bound head, both kinds of chips, and the exact one-place exits. -/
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

variable (wk : Woken k₀ d p₀ f l₀ u h b e c w t₀ t₁ p₁ W₁ l₁ g d' p₂ f' l₂)
include wk

theorem Woken.height : HeightAt f' u c := by
  obtain ⟨_,q⟩ := ((wk.tables s).full.2 _ wk.at_root).exists
  exact ⟨wk.cfg.high,_,⟨_,q,(wk.kept s q).1⟩,wk.cfg.next⟩

section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem Woken.kind (m : Offset g i j) (a : Kind l₁ i x) : Kind l₂ j x :=
  ⟨_,wk.mark m (Exists.choose_spec a)⟩

theorem Woken.viaF (m : Offset g i j) (a : ViaF (lookup p₁) l₁ i (zero A)) :
    ViaF (lookup p₂) l₂ j u := ⟨wk.parent m wk.first a.1,wk.normal⟩

theorem Woken.viaG (m : Offset g i j) (a : ViaG (lookup p₁) l₁ i (zero A)) :
    ViaG (lookup p₂) l₂ j u := by
  obtain ⟨k,q,r,n⟩ := a
  obtain ⟨_,t⟩ := wk.add.total _ (wk.cfg.marks.total.domain (Exists.choose_spec r))
  exact ⟨_,wk.parent m t q,wk.kind t r,wk.viaF t n⟩

theorem Woken.viaT (m : Offset g i j) (a : ViaT (lookup p₁) l₁ i (zero A)) :
    ViaT (lookup p₂) l₂ j u := by
  obtain ⟨k,q,r,n⟩ := a
  obtain ⟨_,t⟩ := wk.add.total _ (wk.cfg.marks.total.domain (Exists.choose_spec r))
  exact ⟨_,wk.parent m t q,wk.kind t r,wk.viaG t n⟩

theorem Woken.leaf (m : Offset g i j) (a : Leaf (lookup p₁) (slot A (length k₀)) i) :
    Leaf (lookup p₂) d' j := by
  intro v n q
  rw [Encodes.eq wk.edges] at q
  have l : ¬mem j u :=
    opposite (member_ord wk.add.ord (wk.add.bound m).2.2) (wk.add.bound m).2.1
  rcases q with ⟨b,r⟩|⟨_,p,⟨_,r⟩|⟨_,r,t⟩⟩
  · exact l ((member_ord wk.src.tree.ord wk.last).1 _ b _
      (wk.src.tree.back (wk.src.tree.ord.1 _ wk.last _ b) r))
  · exact l (wk.src.tree.back wk.last r)
  have h := (wk.add.less m t).not.mp (SetTree.irrefl _)
  have k := (wk.add.less t m).not.mp (SetTree.irrefl _)
  rcases SetTree.Build.compare _ _ (member_ord (numeral_ord _ _) (wk.add.bound m).1)
    (member_ord (numeral_ord _ _) (wk.add.bound t).1) with v|rfl|v
  · exact h v
  · exact a _ (wk.add.bound p).1 r
  exact k v
end

theorem Woken.loaded (m : Offset g i j) (q : lookup W₁ i v)
    (a : Uniform (zero A) r (Addr (zero A)) v) (n : mem (zero A) r) :
    SizeAt f' j r ∧ Owned f' j u r := by
  have tot := (wk.tables s).full
  obtain ⟨_,t⟩ := (tot.2 _ (wk.add.bound m).2.2).exists
  have k := Bind.real_letter s a n (wk.bind s m q t) wk.first (offset_suffix s wk.add).single
  exact ⟨⟨_,t,k.1⟩,filled tot t k⟩

theorem Woken.point (m : Offset g i j) : Point (lookup p₂) d' f' l₂ j := by
  obtain ⟨n,k,rfl⟩ := (below_slot _ _ _).mp (wk.add.bound m).1
  by_cases z : n = 0
  · subst n
    have eq := (offset_suffix s wk.add).single m wk.first
    subst j
    obtain ⟨_,q⟩ := ((wk.tables s).full.2 _ wk.at_root).exists
    exact .inl ⟨wk.normal,_,⟨_,q,(wk.kept s q).1⟩,wk.cfg.pos⟩
  have h := wk.cfg.words.get (Nat.zero_le _) k
  rw [letter,if_neg z] at h
  by_cases v : n % 3 = 0
  · rw [if_pos v] at h
    obtain ⟨r,_,l,_,_,p,t⟩ := wk.cfg.exit k z v
    obtain ⟨_,rfl⟩ := (t _ _).mp ((filled wk.cfg.words.total h wk.cfg.tip _ _).mpr
      ⟨⟨z_one A,.inr rfl⟩,rfl⟩)
    obtain ⟨y,b⟩ := wk.loaded s m h wk.cfg.tip (z_one A)
    exact .inr (.inr (.inr ⟨wk.kind m r,wk.clean m,wk.leaf m l,y,_,wk.viaT m p,b⟩))
  rw [if_neg v] at h
  refine .inr (.inr (.inl ⟨_,_,?_,wk.height s,wk.loaded s m h wk.cfg.chips
    (wk.cfg.high.1 _ wk.cfg.next.1 _ wk.cfg.pos)⟩))
  by_cases l : n % 3 = 1
  · obtain ⟨r,p⟩ := wk.cfg.viaF k l
    exact .inl ⟨wk.kind m r,wk.viaF m p⟩
  obtain ⟨r,p⟩ := wk.cfg.viaG k (by omega)
  exact .inr ⟨wk.kind m r,wk.viaG m p⟩

#print axioms Woken.point

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
