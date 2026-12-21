import OneYTruth.WeakTR.PortShadowTurn

/-! Reduction of a hypothetical bad locked play in (5) to the visible game with one fixed mark bound. -/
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

def BoundedMarks (c x : Obj A) :=
  ∃ d p f l, x = Diagram d p f l ∧ MarkedBy d l c

def StaticRun (c x y : Obj A) := StaticMove x y ∧ BoundedMarks c y

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem BoundedMarks.unpack : BoundedMarks c (Diagram d p₀ f l₀) ↔ MarkedBy d l₀ c := by
  constructor
  · rintro ⟨_,_,_,_,e,r⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := diagram_inj e
    exact r
  exact fun t => ⟨_,_,_,_,rfl,t⟩

theorem boundedMarks_low (c₀ : Shown B Γ p) (x₀ : Shown B Γ q) :
    Defined B Γ (fun τ => BoundedMarks (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)).eq ((h1.comp ((m2.trans (m3.trans m4)).ground B)).pair ((h2.comp ((m3.trans m4).ground B)).pair ((h3.comp (m4.ground B)).pair h4)))))
      (markedBy_def s (h1.comp ((m2.trans (m3.trans m4)).ground B)) h4 (c₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)))))

theorem staticRun_low (c : Obj A) : WRel (StaticRun c) :=
  fun p q => (staticMove_low s A p q).and (boundedMarks_low s (.const _ _) q)

theorem simpleRecord_low (b : Obj A) (u : Shown B Γ p) :
    Defined B Γ (fun τ => SimpleRecord b (p τ)) :=
  (saves_def s (.const _ b) u).and ((labelled_low s u).and
    ((scope_def s (.const _ b) u).and (simpleState_low s u)))

variable {hist : Obj A}

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Shadowed.bounded (book : Register.Ledger L K hist b g t top h c)
    (fr : Frozen D J base scene top good key)
    (pr : Shadowed lib base L hist g h top x y)
    (inside : mem x scene) (lab : Labelled x) : BoundedMarks c y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,m⟩ := pr
  have z := scene_marked fr inside lab
  exact BoundedMarks.unpack.mpr (m.marked book z.2.1 z)

theorem static_reduction (bk : Directory s a J) (ba : mem base a)
    (one : mem (tag₁ A) a) (sv : SimpleRecord base x)
    (stars : Based x) (calm : CalmState x) (bad : Bad (LockedPlay J base) x) :
    ∃ c, BoundedMarks c x ∧ Bad (StaticRun c) x := by
  have low : WRel J := bk.wide s
  have play : WRel (LockedPlay J base) := RunMove.low s low _ _
  have test : WRel (Test J (tag₁ A)) := Test.low s (J:=J) low (tag₁ A)
  obtain ⟨scene,top,good,key,m,ch,fr⟩ := close_answers s (J:=J) base x low
  obtain ⟨lib,tab⟩ := archive s fr
  obtain ⟨hist,hs⟩ := histories s (J:=J) (K:=Test J (tag₁ A)) low test lib base scene
  obtain ⟨_,_,g,_,h,c,book⟩ := Register.ledger s (J:=Test J (tag₁ A)) test hist fr.ord
  let H x y := mem x scene ∧ SimpleRecord base x ∧ Based x ∧
    Shadowed lib base (Test J (tag₁ A)) hist g h top x y ∧ CalmState y
  have hl : WRel H := fun l r => (Defined.arithmetic s (l.mem (.const _ _))).and
    ((simpleRecord_low s base l).and ((based_low s l).and
    ((shadowed_low s test lib base hist g h top l r).and (calmState_low s r))))
  have frm : Framed x := by
    obtain ⟨_,_,_,_,_,rfl,f,_⟩ := sv.1
    exact Framed.unpack.mpr f
  have init : H x x := ⟨m,sv,stars,shadow_start s frm,calm⟩
  refine ⟨c,init.2.2.2.1.bounded book fr m sv.2.1,
    simulate s (J:=LockedPlay J base) (L:=H) play (staticRun_low s c) hl ?_ init bad⟩
  rintro _ _ ⟨i,r,u,⟨_,_,_,_,_,_,_,_,_,rfl,rfl,p⟩,k⟩ e
  have q := CalmState.unpack.mp k
  obtain ⟨z,mv,iz,bz,sel⟩ := select_bad s bk ba fr tab ch r u (p.root_solid q) i e
  have save := r.step s mv
  obtain ⟨v,pr,step⟩ := p.turn s book hs fr bk ba one tab q (scene_marked fr i r.2.1)
    r.1.rooted mv.1 iz save.2.1 sel
  exact ⟨z,v,bz,⟨iz,save,u.step s mv,pr,k.step s step⟩,step,
    pr.bounded book fr iz save.2.1⟩

#print axioms static_reduction
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
