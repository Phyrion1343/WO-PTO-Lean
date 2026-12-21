import OneYTruth.WeakTR.Flatten

/-! Recover literal formulas, ensuring every class slot comes from the supplied context. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Flat

variable {U V : Ctx N R (Cl N R) X} {T : Ctx N R (Cl N R) Y}
  {S : Ctx N R (Cl N R) Z} {H G : X → Cl N R} {p q : Rule N R}

def NamesIn (B : Structure N R O) (U : Ctx N R (Cl N R) X) (P : X → Prop) :=
  ∃ (p : Form) (n : ℕ → X → N) (r : ℕ → X → R) (h : ℕ → X → Cl N R),
    Low p ∧ (∀ i, Term U.num (n i)) ∧ (∀ i, Term U.real (r i)) ∧ (∀ i, h i ∈ U.ord) ∧
    ∀ x, (wide B).holds (env n r h x) p ↔ P x

namespace NamesIn
theorem imp (a : NamesIn B U P) (b : NamesIn B U Q) :
    NamesIn B U (fun x => P x → Q x) := by
  obtain ⟨p,n,r,h,l,i,j,k,t⟩ := a
  obtain ⟨q,n',r',h',l',i',j',k',t'⟩ := b
  let e : Names := ⟨(2*·),(2*·),(2*·)⟩
  let o : Names := ⟨(2*·+1),(2*·+1),(2*·+1)⟩
  refine ⟨(p.rename e).imp (q.rename o),interlace n n',interlace r r',interlace h h',
    (l.rename _).imp (l'.rename _),Term.interlace i i',Term.interlace j j',?_,fun x => ?_⟩
  · intro x
    unfold interlace
    split
    · exact k _
    exact k' _
  rw [Frame.holds,F.rename_spec,F.rename_spec]
  simpa only [e,o,Val.subst,env,Function.comp_def,SetTree.even,SetTree.odd] using
    imp_congr (t x) (t' x)

theorem lower {C : Type} {D : Set (X → C)} {u : X × Y → C}
    (t : u ∈ lift D) (z y : Y) (x : X) :
    (fun x => u (x,z)) ∈ D ∧ u (x,y) = u (x,z) := by
  obtain ⟨⟨_,h⟩,rfl⟩ := t
  exact ⟨h,rfl⟩

theorem down {C : Type} {D : Set (X → C)} {u : X × Y → C}
    (t : u ∈ lift D) (z : Y) : (fun x => u (x,z)) ∈ D := by
  obtain ⟨⟨_,h⟩,rfl⟩ := t
  exact h

variable [Nonempty N] [Nonempty R]
omit [Nonempty R] in
theorem num {P : X → N → Prop} (p : NamesIn B U.n (fun x => P x.1 x.2)) :
    NamesIn B U (fun x => ∀ i, P x i) := by
  obtain ⟨p,a,b,c,low,l,u,v,t⟩ := p
  let z := Classical.arbitrary N
  obtain ⟨d,w,h,r⟩ := Term.bind l z
  let σ : Names := ⟨d,id,id⟩
  refine ⟨.all .num 0 (p.rename σ),w,(fun i x => b i (x,z)),(fun i x => c i (x,z)),
    Low.num _ (low.rename _),h,(fun i => ((u i).pull z).1),(fun i => down (v i) z),fun x => forall_congr' fun y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (r i x y).symm,
    fun i _ => (((u i).pull z).2 x y).symm,
    fun i _ => (lower (v i) z y x).2.symm⟩

omit [Nonempty N] in
theorem real {P : X → R → Prop} (p : NamesIn B U.s (fun x => P x.1 x.2)) :
    NamesIn B U (fun x => ∀ i, P x i) := by
  obtain ⟨p,a,b,c,low,l,u,v,t⟩ := p
  let z := Classical.arbitrary R
  obtain ⟨d,w,h,r⟩ := Term.bind u z
  let σ : Names := ⟨id,d,id⟩
  refine ⟨.all .set 0 (p.rename σ),(fun i x => a i (x,z)),w,(fun i x => c i (x,z)),
    Low.real _ (low.rename _),(fun i => ((l i).pull z).1),h,(fun i => down (v i) z),fun x => forall_congr' fun y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (((l i).pull z).2 x y).symm,
    fun i _ => (r i x y).symm,
    fun i _ => (lower (v i) z y x).2.symm⟩

end NamesIn

theorem Expr.syntax_of [Nonempty N] [Nonempty R] (d : Expr B U P)
    (e : ∀ i j, B.eqN i j ↔ i = j) (l : U.ord.Nonempty) :
    NamesIn B U P := by
  induction d with
  | bot =>
    exact ⟨.bot,fun _ _ => Classical.arbitrary N,fun _ _ => Classical.arbitrary R,
      fun _ => l.choose,.bot,fun _ => Term.const _,fun _ => Term.const _,
      fun _ => l.choose_spec,fun _ => Iff.rfl⟩
  | @eq X U i j a b =>
    exact ⟨equ 0 1,interlace (fun _ => i) (fun _ => j),fun _ _ => Classical.arbitrary R,
      fun _ => l.choose,.equ _ _,Term.interlace (fun _ => a) (fun _ => b),
      fun _ => Term.const _,fun _ => l.choose_spec,fun _ => e _ _⟩
  | @test X U t i j a b =>
    exact ⟨tst t 0 1,interlace (fun _ => i) (fun _ => j),fun _ _ => Classical.arbitrary R,
      fun _ => l.choose,.tst _ _ _,Term.interlace (fun _ => a) (fun _ => b),
      fun _ => Term.const _,fun _ => l.choose_spec,fun _ => Iff.rfl⟩
  | @bit X U i r a b =>
    exact ⟨Source.bit 0 0, fun _ => i,fun _ => r,fun _ => l.choose,.bit _ _,
      fun _ => a,fun _ => b,fun _ => l.choose_spec,fun _ => Iff.rfl⟩
  | @call X U h i r g a b =>
    exact ⟨occ 0 0 0,fun _ => i,fun _ => r,fun _ => h,.occ _ _ _,
      fun _ => a,fun _ => b,fun _ => g,fun _ => Iff.rfl⟩
  | arrow _ _ a b => exact (a l).imp (b l)
  | num _ ih => exact .num (ih ⟨_,⟨⟨_,l.choose_spec⟩,rfl⟩⟩)
  | real _ ih => exact .real (ih ⟨_,⟨⟨_,l.choose_spec⟩,rfl⟩⟩)

#print axioms Expr.syntax_of
end Flat

end OneY.WeakTR.Source
