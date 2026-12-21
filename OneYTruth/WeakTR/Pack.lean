import OneYTruth.WeakTR.Sealed

/-! Only finitely many actual class parameters participate in a new request. -/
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

variable {E F : Cl N R} {I : Index B} (s : Basis B)
theorem Seal.closed (a : Seal B E) : Closed B E := ⟨E,a,From.self E⟩

include s
theorem append (a : Seal B E) (J : Index B) {q : Param N R} (b : Op₂ B q) :
    ∃ G F, Seal B G ∧ From B G E ∧ From B G F ∧ Solves J (q E) F := by
  obtain ⟨A⟩ := s.arith
  let c := A.raw.zero
  let d := A.raw.S c
  obtain ⟨m,I,p,l,u⟩ := a
  obtain ⟨K,w⟩ := sum s.eq I J A
  obtain ⟨Z,y⟩ := s.solve K _ (Op.combine A c d l b)
  let G := atStage B Z
  have g : Seal B G := ⟨⟨Z,rfl⟩,K,_,Op.combine A c d l b,y⟩
  have prev : Closed B E := ⟨E,⟨m,I,p,l,u⟩,From.self _⟩
  have old : Closed B (pull (Tag A c) G) := ⟨G,g,_,Op.tag A c,rfl⟩
  obtain ⟨e,r⟩ := project w (Tag.inj A c) (Tag.inj A d)
    (Tag.disjoint A (A.succ_ne c).symm) u y (old.difference prev s)
  exact ⟨G,_,g,⟨_,Op.tag A c,e⟩,⟨_,Op.tag A d,rfl⟩,r⟩

theorem merge (a : Seal B E) (b : Seal B F) :
    ∃ G, Seal B G ∧ From B G E ∧ From B G F := by
  obtain ⟨v,J,q,h,t⟩ := b
  have o : Op₂ B (fun _ => q) := fun _ v => h v
  obtain ⟨G,Y,g,x,y,z⟩ := append s a J (q:=fun _ => q) o
  have m : Closed B Y := ⟨G,g,y⟩
  have n : Closed B F := ⟨F,⟨v,J,q,h,t⟩,From.self _⟩
  exact ⟨G,g,x,(z.unique t (m.difference n s)) ▸ y⟩

theorem inhabited : ∃ E, Seal B E := by
  have z : B.sets (fun _ => False) := s.separate _ .bot
  obtain ⟨D,d⟩ := z
  have e : ∀ i, ¬B.mem i D := fun i => Eq.mp (congrFun d i)
  let I : Index B := ⟨D,D,⟨fun i m => (e i m).elim,
    fun _ h => (e _ h.choose_spec.1).elim⟩⟩
  obtain ⟨E,r⟩ := s.solve I id Op.id
  exact ⟨_,⟨E,rfl⟩,I,id,Op.id,r⟩

theorem finite {α : Type} (t : Finset α) (r : α → Cl N R) (h : ∀ i ∈ t, Closed B (r i)) :
    ∃ E, Seal B E ∧ ∀ i ∈ t, From B E (r i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨E,a⟩ := inhabited s
    exact ⟨E,a,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨E,a,d⟩ := ih fun j m => h j (Finset.mem_insert_of_mem m)
    obtain ⟨F,b,g⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨G,w,x,y⟩ := merge s a b
    refine ⟨G,w,fun j m => ?_⟩
    rcases Finset.mem_insert.mp m with rfl|m
    · exact y.trans g
    exact x.trans (d _ m)

theorem parameters (t : Finset ℕ) (r : ℕ → Subtype (Closed B)) :
    ∃ E, Seal B E ∧ ∃ v : ℕ → Rule N R, (∀ i, Op B (v i)) ∧
      ∀ i ∈ t, v i E = (r i).val := by
  obtain ⟨E,h,u⟩ := finite s t (fun i => (r i).val) (fun i _ => (r i).property)
  have get (i : ℕ) : ∃ p, Op B p ∧ (i ∈ t → p E = (r i).val) := by
    by_cases m : i ∈ t
    · obtain ⟨p,h,e⟩ := u i m
      exact ⟨p,h,fun _ => e⟩
    exact ⟨id,Op.id,fun a => (m a).elim⟩
  choose v g e using get
  exact ⟨E,h,v,g,e⟩

#print axioms append
#print axioms parameters
end Flat

end OneY.WeakTR.Source
