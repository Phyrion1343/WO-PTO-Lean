import OneYTruth.Gap.SetTreeIndex

/-! Coding the product of two represented index domains. -/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D}

open Thin Reduct

open Thin.Truth Levels.History
namespace Build

namespace Relative
open Skolem

namespace SecondCase
open Thin.HeadClock Uniform
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {Γ : Set (X → Model A)} {Δ : Set (Y → Model A)} {Θ : Set (Z → Model A)}
  {I J : Type} {a b : Obj A} {P Q : X → Prop} {p : Data a b}
  {π : Y → X} {ρ : Z → Y} {k n : ℕ}

variable {T : Words A I} {S : Words A J} [LinearOrder I] [LinearOrder J]

noncomputable def join (x y : Old (rel a b)) : Old (rel a b) :=
  copy a b ⟨_,HC.pair x.property y.property⟩

theorem split {x y z w : Old (rel a b)} (e : join x y = join z w) : x = z ∧ y = w := by
  obtain ⟨l,r⟩ := pair_split (congrArg (fun u : Old (rel a b) => u.val.val) e)
  exact ⟨Subtype.ext (Subtype.ext l),Subtype.ext (Subtype.ext r)⟩

theorem joined {x y z : X → Old (rel a b)}
    (w : Link a b Γ z) (l : Link a b Γ x) (r : Link a b Γ y) :
    BoundedDef.Def (rel a b) Γ (fun u => z u = join (x u) (y u)) := by
  refine (PacketTower.pair w l r).congr ?_
  intro u
  exact ((core_L A).window.pair (z u).val (x u).val (y u).val).trans
    (pair_iff.trans (⟨fun t => Subtype.ext (Subtype.ext t),
      fun t => congrArg (fun u : Old (rel a b) => u.val.val) t⟩))

theorem exOld (p : Data a b) {P : X → Old (rel a b) → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → Old (rel a b), Link a b Δ y → BoundedDef.Def (rel a b) Δ (fun z => P (π z) (y z))) :
    BoundedDef.Def (rel a b) Γ (fun x => ∃ y, P x y) :=
  (d Prod.fst (Inc.fst Γ Subtype.val) Prod.snd (BoundedDef.Term.snd Γ Subtype.val)).ex
    (BoundedDef.olds p.head)

theorem someOld (p : Data a b) {P : X → Old (rel a b) → Prop}
    (d : ∀ {Y : Type} {Δ : Set (Y → Model A)} (π : Y → X), Inc Δ Γ π →
      ∀ y : Y → Old (rel a b), Link a b Δ y → Test Δ (fun z => P (π z) (y z))) :
    Test Γ (fun x => ∃ y, P x y) :=
  Test.byCode p.head.carrier (code_range (BoundedDef.olds p.head)) d

def prodWords (T : Words A I) (S : Words A J) : Words A (Lex (I × J)) :=
  fun Γ f => T Γ (fun x => (ofLex (f x)).1) ∧ S Γ (fun x => (ofLex (f x)).2)

theorem Track.equal (h : Track a b I T) {i j : X → I} (l : T Γ i) (r : T Γ j) :
    BoundedDef.Def (rel a b) Γ (fun x => i x = j x) :=
  ((h.less l r).neg.and (h.less r l).neg).congr fun _ => by
    simp [le_antisymm_iff, and_comm]

theorem Track.prod (p : Data a b) (h : Track a b I T) (g : Track a b J S) :
    Track a b (Lex (I × J)) (prodWords T S) := by
  refine ⟨fun Γ i => ⟨h.const Γ _,g.const Γ _⟩, ?_,?_,?_,?_,?_⟩
  · intro X Y Γ Δ π i d m
    exact ⟨h.comp (i := fun x => (ofLex (i x)).1) d.1 m,
      g.comp (i := fun x => (ofLex (i x)).2) d.2 m⟩
  · intro X Γ i j l r
    exact ((h.less l.1 r.1).or ((h.equal l.1 r.1).and (g.less l.2 r.2))).congr
      fun _ => Prod.Lex.lt_iff.symm
  · obtain ⟨c,l,x⟩ := h.code
    obtain ⟨d,r,y⟩ := g.code
    refine ⟨fun i => join (c (ofLex i).1) (d (ofLex i).2),?_,?_⟩
    · intro i j e
      exact ofLex.injective (Prod.ext (l (split e).1) (r (split e).2))
    intro X Γ i z u w
    let q (v : X) := ∃ m n, m = c (ofLex (i v)).1 ∧ n = d (ofLex (i v)).2 ∧ z v = join m n
    have s : BoundedDef.Def (rel a b) Γ q := by
      unfold q
      refine exOld p ?_
      intro Y Δ π a' m v
      refine exOld p ?_
      intro Z Θ ρ b' n t
      refine (x (h.comp u.1 (a'.trans b')) (b'.term v)).and ?_
      exact (y (g.comp u.2 (a'.trans b')) t).and (joined ((a'.trans b').term w) (b'.term v) t)
    exact s.congr fun _ => by simp [q]
  · intro X Γ P d
    have e : Test Γ (fun x => ∃ i j, P x (toLex (i,j))) := by
      refine h.some ?_
      intro Y Δ π v i l
      refine g.some ?_
      intro Z Θ ρ w j r
      exact d _ (v.trans w) (fun z => toLex (i (ρ z),j z)) ⟨h.comp (i := i) l w,r⟩
    exact e.congr fun x => ⟨fun ⟨i,j,q⟩ => ⟨_,q⟩,fun ⟨i,q⟩ => ⟨_,_,q⟩⟩
  intro P d e
  let Q (i : I) := ∃ j, P (toLex (i,j))
  have t : ∀ {X : Type} {Γ : Set (X → Model A)} (i : X → I),
      T Γ i → Test Γ (fun x => Q (i x)) := by
    intro X Γ i l
    refine g.some ?_
    intro Y Δ π m j r
    exact d _ ⟨h.comp (i := i) l m,r⟩
  obtain ⟨z,u⟩ := e
  obtain ⟨i,q,r⟩ := h.min t ⟨(ofLex z).1,(ofLex z).2,u⟩
  obtain ⟨j,v,w⟩ := g.min (P := fun j => P (toLex (i,j)))
    (fun _ k => d _ ⟨h.const _ i,k⟩) q
  refine ⟨_,v,fun z lt f => ?_⟩
  rcases Prod.Lex.lt_iff.mp lt with l|⟨e,l⟩
  · exact r _ l ⟨_,f⟩
  refine w _ l ?_
  change (ofLex z).1 = i at e
  rw [← e]
  exact f

#print axioms Track.prod

end SecondCase

end Relative

end Build

end OmegaY.PTO.Gap.SetTree
