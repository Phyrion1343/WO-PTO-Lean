import OneYTruth.Gap.AuxRename

/-! Parameter-sensitive definability in the auxiliary language. -/
namespace OmegaY.PTO.Gap.Aux
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term interlace along lift)
variable {K r m : ℕ} {N R O X Y Z : Type} {B : Frame K r m N R O}
  {S : Signature K r m}

structure Ctx (N R O X : Type) where
  num : Set (X → N)
  real : Set (X → R)
  ord : Set (X → O)

variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

structure Map (Δ : Ctx N R O Y) (Γ : Ctx N R O X) (π : Y → X) : Prop where
  num : ∀ {a}, Term Γ.num a → Term Δ.num (a ∘ π)
  real : ∀ {a}, Term Γ.real a → Term Δ.real (a ∘ π)
  ord : ∀ {a}, Term Γ.ord a → Term Δ.ord (a ∘ π)

theorem Map.trans (f : Map Δ Γ π) (g : Map Θ Δ ρ) : Map Θ Γ (π ∘ ρ) :=
  ⟨fun h => g.num (f.num h),fun h => g.real (f.real h),fun h => g.ord (f.ord h)⟩

def env (n : ℕ → X → N) (a : ℕ → X → R) (b : ℕ → X → O) (x : X) : Val N R O :=
  ⟨fun i => n i x,fun i => a i x,fun i => b i x⟩

def Def (B : Frame K r m N R O) (Γ : Ctx N R O X) (P : X → Prop) :=
  ∃ (p : F K r m) (n : ℕ → X → N) (a : ℕ → X → R) (b : ℕ → X → O),
    (∀ i, Term Γ.num (n i)) ∧ (∀ i, Term Γ.real (a i)) ∧ (∀ i, Term Γ.ord (b i)) ∧
    ∀ x, B.holds (env n a b x) p ↔ P x

namespace Def

theorem comp (p : Def B Γ P) (f : Map Δ Γ π) : Def B Δ (P ∘ π) := by
  obtain ⟨p,n,a,b,l,u,v,t⟩ := p
  exact ⟨p,fun i => n i ∘ π,fun i => a i ∘ π,fun i => b i ∘ π,fun i => f.num (l i),
    fun i => f.real (u i),fun i => f.ord (v i),fun y => t _⟩

theorem congr (p : Def B Γ P) (l : ∀ x, P x ↔ Q x) : Def B Γ Q :=
  (show P = Q from funext fun x => propext (l x)) ▸ p

theorem neg (p : Def B Γ P) : Def B Γ (fun x => ¬P x) := by
  obtain ⟨p,n,a,b,l,u,v,t⟩ := p
  exact ⟨p.neg,n,a,b,l,u,v,fun x => not_congr (t x)⟩

theorem imp (p : Def B Γ P) (q : Def B Γ Q) : Def B Γ (fun x => P x → Q x) := by
  obtain ⟨p,n,a,b,l,u,v,t⟩ := p
  obtain ⟨q,n',a',b',l',u',v',t'⟩ := q
  let e : Names := ⟨(2*·),(2*·),(2*·)⟩
  let o : Names := ⟨(2*·+1),(2*·+1),(2*·+1)⟩
  refine ⟨(p.rename e).imp (q.rename o),interlace n n',interlace a a',interlace b b',
    Term.interlace l l',Term.interlace u u',Term.interlace v v',fun x => ?_⟩
  rw [Frame.holds,F.rename_spec,F.rename_spec]
  simpa only [e,o,Val.subst,env,Function.comp_def,SetTree.even,SetTree.odd] using
    imp_congr (t x) (t' x)

theorem and (p : Def B Γ P) (q : Def B Γ Q) : Def B Γ (fun x => P x ∧ Q x) :=
  (p.imp q.neg).neg.congr fun _ => by tauto

theorem or (p : Def B Γ P) (q : Def B Γ Q) : Def B Γ (fun x => P x ∨ Q x) :=
  (p.neg.imp q).congr fun _ => by tauto

theorem iff (p : Def B Γ P) (q : Def B Γ Q) : Def B Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => iff_iff_implies_and_implies.symm

end Def

def Ctx.n (Γ : Ctx N R O X) : Ctx N R O (X × N) := ⟨along Γ.num id,lift Γ.real,lift Γ.ord⟩
def Ctx.s (Γ : Ctx N R O X) : Ctx N R O (X × R) := ⟨lift Γ.num,along Γ.real id,lift Γ.ord⟩
def Ctx.o (Γ : Ctx N R O X) : Ctx N R O (X × O) := ⟨lift Γ.num,lift Γ.real,along Γ.ord id⟩

theorem Map.n (Γ : Ctx N R O X) : Map Γ.n Γ Prod.fst :=
  ⟨fun t => t.along id,fun t => t.lift,fun t => t.lift⟩
theorem Map.s (Γ : Ctx N R O X) : Map Γ.s Γ Prod.fst :=
  ⟨fun t => t.lift,fun t => t.along id,fun t => t.lift⟩
theorem Map.o (Γ : Ctx N R O X) : Map Γ.o Γ Prod.fst :=
  ⟨fun t => t.lift,fun t => t.lift,fun t => t.along id⟩
#print axioms Def.imp
end OmegaY.PTO.Gap.Aux
