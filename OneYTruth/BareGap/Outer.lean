import OneYTruth.BareGap.Separate

/-! The extension has the same least inductive set. Ground induction is only invoked for classes read from the background. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
open OneY.PairPTO.ACA.Second Reduct Formula Function BoundedDef
open Aux.Tower (Tree)
open scoped Classical
noncomputable section
variable {U W X Y Z : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : ℕ → W → W → Prop} {C : Coding H P} {Γ : Set (X → U)} {Δ : Set (Y → U)}

variable (G : HeadData P) (C : Coding H P) (a o : Space C)
theorem vacant {x : W} (r : ∀ y, ¬Mem P y x) : ∀ y : Space C, ¬mem y (.inl x) := by
  rintro (y|y) h
  · exact r _ h
  exact h

theorem liftSucc {x y : W} (r : ∀ z, Mem P z y ↔ Mem P z x ∨ z = x) :
    ∀ z : Space C, mem z (.inl y) ↔ mem z (.inl x) ∨ z = .inl x := by
  rintro (z|z)
  · exact (r z).trans (or_congr Iff.rfl ⟨congrArg Sum.inl,Sum.inl.inj⟩)
  simp [mem,kids]

theorem least (h : Induct C) : Head.Omega (relate G C a o) (.inl G.omega) := by
  constructor
  · obtain ⟨⟨z,m,v⟩,s⟩ := G.least.1
    refine ⟨⟨.inl z,m,vacant C v⟩,?_⟩
    intro x l
    obtain ⟨u,p,rfl⟩ := (pure _ _).mp l
    obtain ⟨y,q,t⟩ := s _ p
    exact ⟨.inl y,q,liftSucc C t⟩
  intro x g z l
  obtain ⟨i,b,rfl⟩ := (pure _ _).mp l
  have r : C.Unary (fun y => Mem P y G.omega → mem (.inl y) x) := by
    refine Coding.Unary.old ?_
    intro X Γ f d
    exact (d.mem (Coding.Computed.const C G.omega)).imp
      (apply_unary (C:=C) (Q:=base x) (members x) d)
  refine h r ?_ i b
  intro j t m
  rcases Val.Bounded.decompose G m with e|⟨k,mk,s⟩
  · obtain ⟨u,m,e'⟩ := g.1
    have q : (Sum.inl j : Space C) = u := ext G fun _ => iff_of_false (vacant C e _) (e' _)
    exact q.symm ▸ m
  obtain ⟨u,m',e⟩ := g.2 (.inl k) (t _ mk (Canonical.omega_sub G _ m _ mk))
  have q : (Sum.inl j : Space C) = u := ext G fun _ => (liftSucc C s _).trans (e _).symm
  exact q.symm ▸ m'

theorem basic (h : Induct C) (p : Formula) (m : Basic true p) :
    Valid (relate G C a o) (fun _ => True) p := by
  intro σ ζ _
  cases m with
  | ext =>
    simp (disch := decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact ext G
  | empty =>
    simp (disch := decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
    exact ⟨_,vacant C G.least.1.1.choose_spec.2⟩
  | pair =>
    simp (disch := decide) only [pairAx,real_all,real_iffF,real_alt,Real,bel,
      update_self,update_of_ne]
    exact pair _ _
  | union =>
    simp (disch := decide) only [unionAx,bounded,real_all,real_iffF,Real,bel,
      update_self,update_of_ne]
    exact union _
  | infinity =>
    exact ⟨.inl G.omega,(Head.inductive_real 0 (by decide) (by decide)).mpr
      (by rw [update_self]; exact (least G C a o h).1)⟩
  | reg =>
    simp (disch := decide) only [regAx,Real,real_imp,real_all,update_self,update_of_ne]
    exact regular h _
  | sep m f => exact (real_select f).mpr (separate G a o m σ ζ)



#print axioms basic
end
end OmegaY.PTO.Gap.Thin.HeadClock.Segment.Envelope
