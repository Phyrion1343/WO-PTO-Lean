import OneYTruth.Gap.SetTreeClassChoice
import OneYTruth.Gap.TruthPlace

/-!
# Absolute tests and rows for the countable background

Only pair uniqueness is needed from the larger structure for
absoluteness of the append relation. A transitive substructure
containing omega has the same finite ordinals.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build
variable {a b c d e f g i j k t u v w z : Obj A} {p q l o : X → Obj A}

open Parse
namespace Pass
open Levels
variable {U : Type} {S : ℕ → U → U → Prop}
  (B : Passage S (V A))

theorem append (g v x : U) :
    Val.Append S v x g ↔ Val.Append (V A) (B.e v) (B.e x) (B.e g) := by
  constructor
  · rintro ⟨n,h,d,⟨z,m,p⟩,all⟩
    refine ⟨_,(B.finite _).mp h,(B.onDomain _ _).mp d,
      ⟨_,(B.mem _ _).mp m,(B.pair _ _ _).mp p⟩,?_⟩
    intro u
    constructor
    · intro a
      obtain ⟨u,rfl⟩ := B.down _ _ a
      exact ((all u).mp ((B.mem _ _).mpr a)).imp (B.mem _ _).mp (B.pair _ _ _).mp
    · rintro (l|q)
      · obtain ⟨u,rfl⟩ := B.down _ _ l
        exact (B.mem _ _).mp ((all _).mpr (.inl ((B.mem _ _).mpr l)))
      have e := (pair_iff.mp ((B.pair _ _ _).mp p)).trans (pair_iff.mp q).symm
      exact e ▸ (B.mem _ _).mp m
  · rintro ⟨n,h,d,⟨z,m,p⟩,all⟩
    obtain ⟨z,rfl⟩ := B.down _ _ m
    obtain ⟨n,rfl⟩ := (B.coords p).1
    exact ⟨_,(B.finite _).mpr h,(B.onDomain _ _).mpr d,
      ⟨_,(B.mem _ _).mpr m,(B.pair _ _ _).mpr p⟩,
      fun u => (B.mem _ _).trans ((all _).trans
        (or_congr (B.mem _ _).symm (B.pair _ _ _).symm))⟩

theorem someValue (a d t p v : U) :
    Truth.SomeValue S a d t p v ↔ Truth.SomeValue (V A) (B.e a) (B.e d) (B.e t) (B.e p) (B.e v) := by
  constructor
  · rintro ⟨x,u,l,b,q,g⟩
    exact ⟨_,_,(B.mem _ _).mp l,(B.mem _ _).mp b,(append B _ _ _).mp q,(B.entry _ _ _).mp g⟩
  · rintro ⟨x,u,l,b,q,g⟩
    obtain ⟨x,rfl⟩ := B.down _ _ l
    obtain ⟨u,rfl⟩ := B.down _ _ b
    exact ⟨_,_,(B.mem _ _).mpr l,(B.mem _ _).mpr b,(append B _ _ _).mpr q,
      (B.entry _ _ _).mpr g⟩

theorem eval (a d t f v n : U) :
    Truth.Eval S a d t f v n ↔
    Truth.Eval (V A) (B.e a) (B.e d) (B.e t) (B.e f) (B.e v) (B.e n) := by
  unfold Truth.Eval
  simp only [B.node,B.atom,B.entry,B.conj,someValue B]
  constructor
  · rintro ⟨p,k⟩
    exact ⟨_,k⟩
  · rintro ⟨p,k⟩
    have l : ∃ z, B.e z = p := by
      rcases k with ⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩ <;> exact (B.payload b).2
    obtain ⟨z,rfl⟩ := l
    exact ⟨z,k⟩

theorem part (a d b t : U) :
    Truth.Part S a d b t ↔ Truth.Part (V A) (B.e a) (B.e d) (B.e b) (B.e t) := by
  apply and_congr (B.tree _)
  constructor
  · rintro ⟨c,h⟩
    constructor
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨f,v,n,p,q,u⟩ := c _ ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(B.mem _ _).mp q,(B.validAt _ _ _ _).mp u⟩
    intro f v n m p
    obtain ⟨f,rfl⟩ := B.down _ _ m
    obtain ⟨v,n,rfl,rfl,u⟩ := B.valid_preimage p
    exact (B.entry _ _ _).symm.trans
      ((h _ _ _ ((B.mem _ _).mpr m) u).trans (eval B _ _ _ _ _ _))
  rintro ⟨c,h⟩
  constructor
  · intro z m
    obtain ⟨f,v,n,p,q,u⟩ := c _ ((B.mem _ _).mp m)
    obtain ⟨f,rfl⟩ := B.down _ _ q
    obtain ⟨v,n,rfl,rfl,w⟩ := B.valid_preimage u
    exact ⟨_,_,_,(B.pair _ _ _).mpr p,(B.mem _ _).mpr q,w⟩
  intro f v n m p
  exact (B.entry _ _ _).trans ((h _ _ _ ((B.mem _ _).mp m)
    ((B.validAt _ _ _ _).mp p)).trans (eval B _ _ _ _ _ _).symm)

theorem growth (a d f t z : U) :
    (Mem S z t ∨ ∃ v n, Graph.Pair S z f v ∧ ValidAt S d f v n ∧ Eval S a d t f v n) ↔
    (Mem (V A) (B.e z) (B.e t) ∨ ∃ v n, Graph.Pair (V A) (B.e z) (B.e f) v ∧
      ValidAt (V A) (B.e d) (B.e f) v n ∧ Eval (V A) (B.e a) (B.e d) (B.e t) (B.e f) v n) := by
  apply or_congr (B.mem _ _)
  constructor
  · rintro ⟨v,n,p,q,u⟩
    exact ⟨_,_,(B.pair _ _ _).mp p,(B.validAt _ _ _ _).mp q,(eval B _ _ _ _ _ _).mp u⟩
  rintro ⟨v,n,p,q,u⟩
  obtain ⟨v,n,rfl,rfl,w⟩ := B.valid_preimage q
  exact ⟨_,_,(B.pair _ _ _).mpr p,w,(eval B _ _ _ _ _ _).mpr u⟩

theorem defines (b w s f p x : U) :
    Defines S (Truth.tests S) b w s f p x ↔
    Defines (V A) (Truth.tests (V A)) (B.e b) (B.e w) (B.e s) (B.e f) (B.e p) (B.e x) := by
  unfold Defines
  apply B.members_iff
  · intro y
    apply and_congr (B.mem _ _)
    apply B.exists_mem
    intro q
    exact and_congr (append B _ _ _) (B.entry _ _ _)
  exact fun _ h => B.down _ _ h.1


end Pass

def Restrict (M : Obj A → Prop) (i : ℕ) (x y : Subtype M) := V A i x.val y.val
def Down (M : Obj A → Prop) := ∀ ⦃x y⦄, M x → mem y x → M y

namespace Core
variable {M : Obj A → Prop}

theorem inductive_iff (tr : Down M) (b : Subtype M) :
    Head.Inductive (Restrict M) b ↔ Head.Inductive (V A) b.val := by
  constructor
  · rintro ⟨⟨x,m,e⟩,s⟩
    refine ⟨⟨x.val,m,fun y l => e ⟨y,tr x.property l⟩ l⟩,?_⟩
    intro x l
    let u : Subtype M := ⟨x,tr b.property l⟩
    obtain ⟨y,h,p⟩ := s u l
    refine ⟨y.val,h,fun z => ⟨?_,?_⟩⟩
    · intro k
      exact ((p ⟨z,tr y.property k⟩).mp k).imp id (congrArg Subtype.val)
    rintro (k|rfl)
    · exact (p ⟨_,tr u.property k⟩).mpr (.inl k)
    exact (p u).mpr (.inr rfl)
  rintro ⟨⟨x,m,e⟩,s⟩
  refine ⟨⟨⟨x,tr b.property m⟩,m,fun y => e y.val⟩,?_⟩
  intro x l
  obtain ⟨y,h,p⟩ := s x.val l
  exact ⟨⟨y,tr b.property h⟩,h,fun z =>
    (p z.val).trans (or_congr Iff.rfl Subtype.val_inj)⟩


theorem finite_iff (tr : Down M) (w : M (omega A)) (n : Subtype M) :
    FiniteOrd (Restrict M) n ↔ FiniteOrd (V A) n.val := by
  constructor
  · intro l b h
    exact (least A).2 b h _ (l ⟨_,w⟩ ((inductive_iff tr _).mpr (least A).1))
  exact fun l b h => l b.val ((inductive_iff tr _).mp h)

def passage (tr : Down M) (w : M (omega A)) :
    Passage (Restrict M) (V A) where
  e := ⟨Subtype.val,Subtype.val_injective⟩
  mem _ _ := Iff.rfl
  down x y m := ⟨⟨y,tr x.property m⟩,rfl⟩
  finite := finite_iff tr w

theorem functionTo (tr : Down M) (w : M (omega A)) (x f : Subtype M) :
    Val.FunctionTo (Restrict M) x f ↔ Val.FunctionTo (V A) x.val f.val := by
  let B := passage tr w
  constructor
  · rintro ⟨n,h,p,q⟩
    refine ⟨_,(B.finite _).mp h,(B.onDomain _ _).mp p,?_⟩
    intro i y e
    obtain ⟨⟨i,rfl⟩,⟨y,rfl⟩⟩ := B.entry_coords e
    exact (B.mem _ _).mp (q _ _ ((B.entry _ _ _).mpr e))
  rintro ⟨n,h,p,q⟩
  let u : Subtype M := ⟨n,tr w (h _ (least A).1)⟩
  exact ⟨u,(B.finite u).mpr h,(B.onDomain _ _).mpr p,
    fun _ _ e => (B.mem _ _).mpr (q _ _ ((B.entry _ _ _).mp e))⟩

end Core

end Build

end OmegaY.PTO.Gap.SetTree
