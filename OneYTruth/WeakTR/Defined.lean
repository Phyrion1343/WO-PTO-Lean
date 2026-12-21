import OneYTruth.Gap.AuxGround
import OneYTruth.WeakTR.Base

/-! Parameters may include classes. Quantifier closure is restricted to the two lower sorts. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

theorem Low.rename {p : Form} (h : Low p) (σ : Names) : Low (p.rename σ) := by
  induction h generalizing σ with
  | bot => exact .bot
  | equ i j => exact .equ (σ.num i) (σ.num j)
  | tst t i j => exact .tst t (σ.num i) (σ.num j)
  | bit i X => exact .bit (σ.num i) (σ.real X)
  | occ Z i X => exact .occ (σ.ord Z) (σ.num i) (σ.real X)
  | imp _ _ a b => exact (a σ).imp (b σ)
  | num i _ a => rw [F.rename]; exact .num _ (a _)
  | real i _ a => rw [F.rename]; exact .real _ (a _)

def Defined (B : Structure N R O) (Γ : Ctx N R O X) (P : X → Prop) :=
  ∃ (p : Form) (n : ℕ → X → N) (a : ℕ → X → R) (b : ℕ → X → O),
    Low p ∧ (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (a i)) ∧ (∀ i, Term Γ.ord (b i)) ∧
    ∀ x, B.holds (env n a b x) p ↔ P x

namespace Defined

theorem comp (p : Defined B Γ P) (f : Map Δ Γ π) : Defined B Δ (P ∘ π) := by
  obtain ⟨p,n,a,b,h,l,u,v,t⟩ := p
  exact ⟨p,fun i => n i ∘ π,fun i => a i ∘ π,fun i => b i ∘ π,h,fun i => f.num (l i),
    fun i => f.real (u i),fun i => f.ord (v i),fun y => t _⟩

theorem congr (p : Defined B Γ P) (l : ∀ x, P x ↔ Q x) : Defined B Γ Q :=
  (show P = Q from funext fun x => propext (l x)) ▸ p

theorem neg (p : Defined B Γ P) : Defined B Γ (fun x => ¬P x) := by
  obtain ⟨p,n,a,b,h,l,u,v,t⟩ := p
  exact ⟨p.neg,n,a,b,h.neg,l,u,v,fun x => not_congr (t x)⟩

theorem imp (p : Defined B Γ P) (q : Defined B Γ Q) : Defined B Γ (fun x => P x → Q x) := by
  obtain ⟨p,n,a,b,h,l,u,v,t⟩ := p
  obtain ⟨q,n',a',b',h',l',u',v',t'⟩ := q
  let e : Names := ⟨(2*·),(2*·),(2*·)⟩
  let o : Names := ⟨(2*·+1),(2*·+1),(2*·+1)⟩
  refine ⟨(p.rename e).imp (q.rename o),interlace n n',interlace a a',interlace b b',
    (h.rename _).imp (h'.rename _),Term.interlace l l',Term.interlace u u',Term.interlace v v',fun x => ?_⟩
  rw [Frame.holds,F.rename_spec,F.rename_spec]
  simpa only [e,o,Val.subst,env,Function.comp_def,SetTree.even,SetTree.odd] using
    imp_congr (t x) (t' x)

theorem and (p : Defined B Γ P) (q : Defined B Γ Q) : Defined B Γ (fun x => P x ∧ Q x) :=
  (p.imp q.neg).neg.congr fun _ => by tauto

theorem or (p : Defined B Γ P) (q : Defined B Γ Q) : Defined B Γ (fun x => P x ∨ Q x) :=
  (p.neg.imp q).congr fun _ => by tauto

theorem iff (p : Defined B Γ P) (q : Defined B Γ Q) : Defined B Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => iff_iff_implies_and_implies.symm


theorem atClass {z : X → O} {n : X → N} {r : X → R}
    (u : Term Γ.ord z) (v : Term Γ.num n) (w : Term Γ.real r) :
    Defined B Γ (fun x => atStage B (z x) (n x) (r x)) :=
  ⟨occ 0 0 0,fun _ => n,fun _ => r,fun _ => z,.occ _ _ _,
    fun _ => v,fun _ => w,fun _ => u,fun _ => Iff.rfl⟩

theorem arithmetic [Nonempty O] {c : Bool} (s : Model c B)
    {A : SetTree.Arithmetic B.test B.sets} (p : SetTree.Def A (ground B Γ) P) :
    Defined B Γ P := by
  obtain ⟨q,n,a,l,m,e⟩ := p
  choose f t v using fun i => recover (m i)
  let o := Classical.arbitrary O
  refine ⟨F.numbers q,n,f,fun _ _ => o,Low.numbers q,l,t,fun _ => Term.const _,fun x => ?_⟩
  rw [B.numbers s.eq]
  have eq : (fun i => B.read (f i x)) = (fun i => (a i x).val) := by
    funext i
    rw [← v i]
    rfl
  exact Iff.trans (by rw [← eq]; rfl) (e x)

end Defined
#print axioms Defined.imp

end OneY.WeakTR.Source
