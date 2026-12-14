import OneYTruth.Gap.AuxGround

/-! Expanded separation and induction for internally coded sets, and
quantification over the quotient using only number and real variables. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

open SetTree (Expr Obj Point Visible elem mem node)
variable {A : SetTree.Arithmetic B.test B.sets} [Nonempty N] [Nonempty R] [Nonempty O]
  [LinearOrder O] (h : Good B S)

abbrev Object (Γ : Ctx N R O X) (f : X → Obj A) := Expr (ground B Γ) f

include h
theorem exPoint {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ p : Y → Point A, Visible (ground B Δ) p → Def B Δ (fun y => P (π y) (elem (p y)))) :
    Def B Γ (fun x => ∃ z, P x z) := by
  have f : Def B Γ (fun x => ∃ r : R, ∃ i : N, ∃ h : Induct B.sets (SetTree.Edge A (asReal B r)),
      P x (node ⟨asReal B r,h⟩ i)) := by
    refine exR ?_
    intro Y Δ π m r l
    refine exN ?_
    intro Z Θ ρ n i k
    let T (z : Z) := Induct B.sets (SetTree.Edge A (asReal B (r (ρ z))))
    let q (z : {z // T z}) : Point A := ⟨⟨asReal B (r (ρ z.val)),z.property⟩,i z.val⟩
    have v : Visible (ground B (Θ.sub T)) q := ⟨visible B ((n.real l).sub T),k.sub T⟩
    have t : Def B Θ T := arithmetic h (SetTree.Def.induct A (visible B (n.real l)))
    exact Def.guard t (d _ ((m.trans n).trans (Map.sub Θ T)) q v)
  refine f.congr fun x => ⟨fun ⟨_,_,_,p⟩ => ⟨_,p⟩,?_⟩
  rintro ⟨z,p⟩
  obtain ⟨⟨⟨r,h⟩,i⟩,rfl⟩ := SetTree.points z
  obtain ⟨u,rfl⟩ := asReal_surj B r
  exact ⟨u,i,h,p⟩

theorem exObj {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → Obj A, Object Δ z → Def B Δ (fun y => P (π y) (z y))) :
    Def B Γ (fun x => ∃ z, P x z) :=
  exPoint h fun π m _ v => d π m _ v.expr

theorem allObj {P : X → Obj A → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ z : Y → Obj A, Object Δ z → Def B Δ (fun y => P (π y) (z y))) :
    Def B Γ (fun x => ∀ z, P x z) :=
  (exObj h (P:=fun x z => ¬P x z) fun i m z t => (d i m z t).neg).neg.congr fun _ => by simp

def Class (P : Obj A → Prop) :=
  ∀ {X : Type} {Γ : Ctx N R O X} {f : X → Obj A}, Object Γ f → Def B Γ (P ∘ f)

omit [Nonempty O] [Nonempty R] in
theorem Class.induct {P : Obj A → Prop} (d : Class P)
    (s : ∀ x, (∀ y, mem y x → P y) → P x) : ∀ x, P x := by
  apply SetTree.induction _ s
  intro g
  refine close h ?_
  intro X Γ f l
  exact d (SetTree.node_def (ground B Γ) g f l).expr

omit [Nonempty R] in
theorem Class.separate {P : Obj A → Prop} (d : Class P) (x : Obj A) :
    ∃ y, ∀ z, mem z y ↔ mem z x ∧ P z := by
  obtain ⟨⟨g,j⟩,rfl⟩ := SetTree.points x
  have s : B.sets (fun i => SetTree.Link g i j ∧ P (node g i)) := by
    refine close h ?_
    intro X Γ f l
    exact (arithmetic h (SetTree.Def.edge A (Γ:=ground B Γ)
      (Term.const g.rel) l (Term.const j))).and (d (SetTree.node_def (ground B Γ) g f l).expr)
  obtain ⟨y,p⟩ := SetTree.box g s
  refine ⟨y,fun z => (p _).trans ⟨?_,?_⟩⟩
  · rintro ⟨i,⟨l,t⟩,rfl⟩
    exact ⟨SetTree.mem_node.mpr ⟨i,l,rfl⟩,t⟩
  rintro ⟨l,t⟩
  obtain ⟨i,a,rfl⟩ := SetTree.mem_elem.mp l
  exact ⟨i,⟨a,t⟩,rfl⟩

#print axioms Class.separate
#print axioms Class.induct
#print axioms exObj
end OmegaY.PTO.Gap.Aux
