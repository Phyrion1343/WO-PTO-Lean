import OneYTruth.WeakTR.FlatTheory

/-! A finite proof using only history-only recursions, for each input proof. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Standard B)
include s
theorem Standard.solve (I : Index B) (d : Op B p) : ∃ Z, Solves I p (atStage B Z) := by
  let U := three N R (Cl N R)
  let u : N × R × Cl N R → Cl N R := fun x => x.2.2
  have t : Visible B U u := Visible.var rfl
  have a : Expr B U (fun x => p x.2.2 x.1 x.2.1) :=
    d t _ (Sub.self U) Prod.fst (fun x => x.2.1) (.inl rfl) (.inl rfl)
  obtain ⟨φ,n,r,h,l,v,b,w,k⟩ := a.syntax_of s.eq ⟨u,rfl⟩
  let y : N × R × Cl N R := (Classical.arbitrary N,I.dom,fun _ _ => False)
  obtain ⟨f,m,_,_,_,e⟩ := pack y Prod.fst v y.1 y.1
  obtain ⟨g,z,g₁,g₂,_,j⟩ := pack y (fun x => x.2.1) b I.dom I.rel
  let σ : Names := ⟨f,g,fun _ => 0⟩
  let V : Val N R O := ⟨m,z,fun _ => Classical.arbitrary O⟩
  have f₀ : ∀ i, (φ.rename σ).free .ord i → i = 0 := by
    intro i v
    obtain ⟨i,_,eq⟩ := φ.rename_free _ _ _ v
    exact eq.symm
  have a₀ := (read_recursion _ _ _).mp (s.sat _ (Law.recurs (l.rename σ) f₀) V)
  simp only [V,g₁,g₂] at a₀
  obtain ⟨E,b₀⟩ := a₀ I.wo
  refine ⟨E,fun i X => ?_⟩
  obtain ⟨H,c,r₀⟩ := b₀ i
  let x := (i,X,cut I (atStage B E) i)
  refine (r₀ X).trans (and_congr Iff.rfl ?_)
  rw [F.rename_spec]
  refine Iff.trans ?_ (k x)
  refine eval (B:=B) (M:=B) l rfl rfl rfl _ _ (funext (e x)) (funext (j x)) ?_
  intro a _
  have h₀ : h a = u := w a
  simp only [Val.subst,env,σ,comp_apply,update_self,h₀]
  exact funext fun i => funext fun X => propext (c i X)

theorem Standard.basis : Basis B := by
  refine ⟨s.eq,s.arithmetic,?_,fun I _ h => s.solve I h⟩
  intro P d
  let U := CtxOf N R N {id} ∅ (Seal B)
  obtain ⟨A⟩ := s.arithmetic
  obtain ⟨D,g⟩ := (SetTree.Def.falsehood A (SetTree.single B.sets)).close
  have b : ∀ i, ¬B.mem i D := fun i => Eq.mp (congrFun g i)
  let I : Index B := ⟨D,D,⟨fun i m => (b i m).elim,
    fun _ h => (b _ h.choose_spec.1).elim⟩⟩
  obtain ⟨E,t⟩ := s.solve I (p:=id) Op.id
  have a : U.ord.Nonempty := ⟨_,_,⟨⟨E,rfl⟩,I,id,Op.id,t⟩,rfl⟩
  obtain ⟨φ,n,r,h,l,v,q,w,k⟩ := d.syntax_of s.eq a
  have get (i) : ∃ z, ∀ x, atStage B z = h i x := by
    obtain ⟨_,⟨⟨z,rfl⟩,_⟩,e⟩ := w i
    exact ⟨z,fun x => by rw [e]⟩
  choose z o using get
  apply s.close
  refine ⟨φ,n,r,fun i _ => z i,l,v,q,fun _ => Term.const _,fun x => ?_⟩
  exact (eval (B:=B) (M:=B) l rfl rfl rfl (env n r (fun i _ => z i) x)
    (env n r h x) rfl rfl (fun i _ => o i x)).trans (k x)
omit s

theorem flatten (P : Presentation) :
    proves false P ↔ Refute axioms (target P) := by
  constructor
  · intro p
    apply OmegaY.PTO.Gap.Aux.complete
    intro B m t
    let E := law m
    let s := normalize_flat m
    let φ : Form := F.numbers (inductionOn (indexOf P.index))
    let v := Val.ident.subst (Env.read 0)
    have z := (E.norm.challenge s.eq (E.env v) P).mpr ((iff_basis P).mp p _ s.basis)
    have g := ((repackMap B).holds (proper_numbers _) v).mp ((E.holds φ v).mp z)
    exact Claim.neg.mp (t ⟨false,0,φ⟩ (by simp [target,φ])) g
  intro p
  exact (models_iff _ _).mpr fun B m => Refute.sound p B (all_real m)

theorem finite_proof {P : Presentation} (h : proves false P) :
    ∃ S : Theory 0 1 1, S.Finite ∧ S ⊆ axioms ∧ Refute S (target P) :=
  ((flatten P).mp h).finite

#print axioms flatten
#print axioms finite_proof
end Flat

end OneY.WeakTR.Source
