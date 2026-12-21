import OneYTruth.WeakTR.Quantify

/-! Compile parameterized definitions into the exact binding conventions of the schemes. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term interlace along lift)
variable {N R O X Y Z : Type} {B : Structure N R O}
  {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

def one (N R O : Type) : Ctx N R O N := ⟨{id},∅,∅⟩
def two (N R O : Type) : Ctx N R O (N × R) := ⟨{Prod.fst},{Prod.snd},∅⟩
def three (N R O : Type) : Ctx N R O (N × R × O) :=
  ⟨{Prod.fst},{fun x => x.2.1},{fun x => x.2.2}⟩

private theorem pack {D : Type} (a : X) (g : X → D) {u : ℕ → X → D}
    (h : ∀ i, Term {g} (u i)) (l r : D) :
    ∃ (σ : ℕ → ℕ) (v : ℕ → D), v 1 = l ∧ v 2 = r ∧ (∀ i, σ i ≠ 1) ∧
      ∀ x i, update v 0 (g x) (σ i) = u i x := by
  classical
  let σ i := if u i = g then 0 else i+3
  let v i := if i = 1 then l else if i = 2 then r else u (i-3) a
  refine ⟨σ,v,by simp [v],by simp [v],fun i => ?_,fun x i => ?_⟩
  · unfold σ
    split <;> omega
  unfold σ
  split
  · rename_i e
    simp [e]
  next e =>
    obtain m|⟨b,t⟩ := h i
    · exact (e m).elim
    simp [v,t]

private theorem fixed {D : Type} (a : X) {u : ℕ → X → D} (h : ∀ i, Term ∅ (u i))
    (i : ℕ) (x : X) : u i a = u i x := by
  obtain z|⟨_,e⟩ := h i
  · exact z.elim
  exact (e a).trans (e x).symm

namespace Defined
variable {c : Bool} (s : Model c B)

theorem close [Nonempty N] {p : N → Prop} (d : Defined B (one N R O) p) (s : Model c B) :
    B.sets p := by
  obtain ⟨q,n,a,b,l,u,v,w,t⟩ := d
  let y := Classical.arbitrary N
  obtain ⟨f,m,_,_,_,e⟩ := pack y id u y y
  let σ : Names := ⟨f,id,id⟩
  let z : Val N R O := ⟨m,fun i => a i y,fun i => b i y⟩
  obtain ⟨S,h⟩ := s.comp z 0 (l.rename σ)
  refine ⟨S,h.trans (funext fun i => propext ?_)⟩
  rw [F.rename_spec]
  exact (Match.holds B q ⟨fun j _ => e i j,fun j _ => fixed y v j i,
    fun j _ => fixed y w j i⟩).trans (t _)

theorem collect [Nonempty N] [Nonempty R] {p : N → R → Prop}
    (d : Defined B (two N R O) (fun x => p x.1 x.2)) (s : Model c B) :
    ∃ E, ∀ i X, atStage B E i X ↔ p i X := by
  obtain ⟨q,n,a,b,l,u,v,w,t⟩ := d
  let y := Classical.arbitrary (N × R)
  obtain ⟨f,m,_,_,_,e⟩ := pack y Prod.fst u y.1 y.1
  obtain ⟨g,r,_,_,_,k⟩ := pack y Prod.snd v y.2 y.2
  let σ : Names := ⟨f,g,id⟩
  let z : Val N R O := ⟨m,r,fun i => b i y⟩
  obtain ⟨E,h⟩ := s.classes z 0 0 (l.rename σ)
  refine ⟨E,fun i X => (h i X).trans ?_⟩
  rw [F.rename_spec]
  exact (Match.holds B q ⟨fun j _ => e (i,X) j,fun j _ => k (i,X) j,
    fun j _ => fixed y w j (i,X)⟩).trans (t (i,X))

theorem solve [Nonempty N] [Nonempty O] {p : N → R → O → Prop}
    (d : Defined B (three N R O) (fun x => p x.1 x.2.1 x.2.2)) (s : Model c B)
    {D L : R} (wo : InternalWO B D L) :
    ∃ E, ∀ i, ∃ H, Earlier B D L E i H ∧
      ∀ X, atStage B E i X ↔ B.mem i D ∧ p i X H := by
  obtain ⟨q,n,a,b,l,u,v,w,t⟩ := d
  let y : N × R × O := (Classical.arbitrary N,D,Classical.arbitrary O)
  obtain ⟨f,m,_,_,_,e⟩ := pack y Prod.fst u y.1 y.1
  obtain ⟨g,r,g₁,g₂,_,k⟩ := pack y (fun x => x.2.1) v D L
  obtain ⟨h,o,_,_,h₁,j⟩ := pack y (fun x => x.2.2) w y.2.2 y.2.2
  let σ : Names := ⟨f,g,h⟩
  let z : Val N R O := ⟨m,r,o⟩
  have fresh : ¬(q.rename σ).free .ord 1 := by
    intro bad
    obtain ⟨i,_,eq⟩ := q.rename_free _ _ _ bad
    exact h₁ i eq
  have a₀ := s.tr z (l.rename σ) fresh
  simp only [z,g₁,g₂] at a₀
  obtain ⟨E,b₀⟩ := a₀ wo
  refine ⟨E,fun i => ?_⟩
  obtain ⟨H,b₁,b₂⟩ := b₀ i
  refine ⟨H,b₁,fun X => (b₂ X).trans (and_congr Iff.rfl ?_)⟩
  rw [F.rename_spec]
  exact (Match.holds B q ⟨fun z _ => e (i,X,H) z,fun z _ => k (i,X,H) z,
    fun z _ => j (i,X,H) z⟩).trans (t (i,X,H))

end Defined
#print axioms Defined.solve

end OneY.WeakTR.Source
