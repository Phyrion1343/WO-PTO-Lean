import OneYTruth.WeakTR.Defined

/-! Only the number and real binders are available here. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

namespace Defined
section

variable [Nonempty N]

theorem unpackN {P : X → N → Prop} (p : Defined B Γ.n (fun x => P x.1 x.2)) :
    ∃ (p : Form) (n : ℕ → X → N) (s : ℕ → X → R) (o : ℕ → X → O),
      Low p ∧ (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (s i)) ∧ (∀ i, Term Γ.ord (o i)) ∧
      ∀ x y, B.holds {(env n s o x) with num := update (fun i => n i x) 0 y} p ↔ P x y := by
  obtain ⟨p,a,b,c,low,l,u,v,t⟩ := p
  let z := Classical.arbitrary N
  obtain ⟨d,w,h,r⟩ := Term.bind l z
  let σ : Names := ⟨d,id,id⟩
  refine ⟨p.rename σ,w,(fun i x => b i (x,z)),(fun i x => c i (x,z)),
    low.rename _,h,(fun i => ((u i).pull z).1),(fun i => ((v i).pull z).1),fun x y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (r i x y).symm,
    fun i _ => (((u i).pull z).2 x y).symm,
    fun i _ => (((v i).pull z).2 x y).symm⟩

theorem exN {P : X → N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.num y → Defined B Δ (fun u => P (π u) (y u))) :
    Defined B Γ (fun x => ∃ y, P x y) := by
  obtain ⟨q,a,b,c,low,l,g,r,t⟩ := unpackN (P:=P) (p _ (Map.n Γ) Prod.snd (.inl (.inl rfl)))
  exact ⟨F.ex .num 0 q,a,b,c,low.exN 0,l,g,r,fun x => (F.ex_num _ _ _ _).trans (exists_congr (t x))⟩

theorem allN {P : X → N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.num y → Defined B Δ (fun u => P (π u) (y u))) :
    Defined B Γ (fun x => ∀ y, P x y) :=
  (exN (P:=fun x y => ¬P x y) (fun π h y l => (p π h y l).neg)).neg.congr fun _ => by simp

end


section

variable [Nonempty R]

theorem unpackR {P : X → R → Prop} (p : Defined B Γ.s (fun x => P x.1 x.2)) :
    ∃ (p : Form) (n : ℕ → X → N) (s : ℕ → X → R) (o : ℕ → X → O),
      Low p ∧ (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (s i)) ∧ (∀ i, Term Γ.ord (o i)) ∧
      ∀ x y, B.holds {(env n s o x) with real := update (fun i => s i x) 0 y} p ↔ P x y := by
  obtain ⟨p,a,b,c,low,l,u,v,t⟩ := p
  let z := Classical.arbitrary R
  obtain ⟨d,w,h,r⟩ := Term.bind u z
  let σ : Names := ⟨id,d,id⟩
  refine ⟨p.rename σ,(fun i x => a i (x,z)),w,(fun i x => c i (x,z)),
    low.rename _,(fun i => ((l i).pull z).1),h,(fun i => ((v i).pull z).1),fun x y => ?_⟩
  rw [F.rename_spec]
  refine Iff.trans (Match.holds _ _ ?_) (t (x,y))
  exact ⟨fun i _ => (((l i).pull z).2 x y).symm,
    fun i _ => (r i x y).symm,
    fun i _ => (((v i).pull z).2 x y).symm⟩

theorem exR {P : X → R → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.real y → Defined B Δ (fun u => P (π u) (y u))) :
    Defined B Γ (fun x => ∃ y, P x y) := by
  obtain ⟨q,a,b,c,low,l,g,r,t⟩ := unpackR (P:=P) (p _ (Map.s Γ) Prod.snd (.inl (.inl rfl)))
  exact ⟨F.ex .set 0 q,a,b,c,low.exR 0,l,g,r,fun x => (F.ex_set _ _ _ _).trans (exists_congr (t x))⟩

theorem allR {P : X → R → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx N R O Y} (π : Y → X), Map Δ Γ π →
      ∀ y, Term Δ.real y → Defined B Δ (fun u => P (π u) (y u))) :
    Defined B Γ (fun x => ∀ y, P x y) :=
  (exR (P:=fun x y => ¬P x y) (fun π h y l => (p π h y l).neg)).neg.congr fun _ => by simp

end


end Defined
#print axioms Defined.allR

end OneY.WeakTR.Source
