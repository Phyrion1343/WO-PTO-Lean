import OneYTruth.Gap.BareRun
import OneYTruth.Gap.Delta

/-!
# Graph parameters for tests from pure definitions in the head

Two replacements followed by union construct the Cartesian product,
even if the head is externally ill-founded. Separation gives each
graph on the entire internal ω. Transitivity then rules out additional
entries when the graph is read in the ambient structure.
-/
namespace OmegaY.PTO.Gap.Thin.TestGraphs
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function

variable {U : Type} {V : ℕ → U → U → Prop}
  {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def Row (V : ℕ → U → U → Prop) (x b r : U) : Prop :=
  ∀ z, Mem V z r ↔ ∃ y, Mem V y b ∧ Graph.Pair V z x y

theorem fiber (M : Head.Model V) (x b : U) : ∃ r, Row V x b r := by
  have n3 : ¬(Graph.pair 1 5 0).free false 3 :=
    fun h => by have := Pure.pair_slots _ _ _ _ h; omega
  have n4 : ¬(Graph.pair 1 5 0).free false 4 :=
    fun h => by have := Pure.pair_slots _ _ _ _ h; omega
  have ax := M.replace (Graph.pair 1 5 0) (Pure.pair_matrix _ _ _) n3 n4
    (update (fun _ => b) 5 x) (fun _ _ => False)
  simp (disch := decide) only [Graph.pair_real,update_self,update_of_ne] at ax
  apply ax
  intro y _
  obtain ⟨z,p⟩ := Image.pair M x y
  exact ⟨z,fun t => ⟨fun q => Image.pair_unique M q p,fun h => h.symm ▸ p⟩⟩

def row : Formula := .all 6 (iffF (bel 6 1) (bounded 7 5 (Graph.pair 6 0 7)))

theorem row_matrix : Matrix false row :=
  Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.bd _ _ (by decide) (Pure.pair_matrix _ _ _)))

theorem row_fresh (i : ℕ) (l : i = 3 ∨ i = 4) : ¬row.free false i := by
  intro h
  have t := Pure.pair_slots 6 0 7 i
  simp only [row,Formula.all,Formula.imp,iffF,bel,bounded,free,forall_const] at h
  grind only

theorem row_real : row.Real V D σ ζ ↔ Row V (σ 0) (σ 5) (σ 1) := by
  simp (disch := decide) only [row,Row,real_all,real_iffF,bounded,bel,Real,Mem,
    Graph.pair_real,update_self,update_of_ne]

theorem product (M : Head.Model V) (a b : U) :
    ∃ f, ∀ z, Mem V z f ↔ ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V z x y := by
  have ax := M.replace row row_matrix (row_fresh 3 (.inl rfl)) (row_fresh 4 (.inr rfl))
    (update (fun _ => a) 5 b) (fun _ _ => False)
  simp (disch := decide) only [row_real,update_self,update_of_ne] at ax
  have unique (x : U) (_ : Mem V x a) : ∃ r, ∀ s, Row V x b s ↔ s = r := by
    obtain ⟨r,h⟩ := fiber M x b
    exact ⟨r, fun _ => ⟨fun q => Image.ext M fun z => (q z).trans (h z).symm,
      fun e => e.symm ▸ h⟩⟩
  obtain ⟨t,ht⟩ := ax unique
  have q := M.union (fun _ => t) (fun _ _ => False) (fun _ => trivial)
  simp (disch := decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,
    update_self,update_of_ne] at q
  obtain ⟨f,hf⟩ := q
  refine ⟨f,fun z => (hf z).trans ⟨?_,?_⟩⟩
  · rintro ⟨r,hr,hz⟩
    obtain ⟨x,hx,e⟩ := (ht r).mp hr
    exact ⟨x,hx,(e z).mp hz⟩
  · rintro ⟨x,hx,hz⟩
    obtain ⟨r,e⟩ := fiber M x b
    exact ⟨r,(ht r).mpr ⟨x,hx,e⟩,(e z).mpr hz⟩

def selectPair (p : BareRun.Binary) : Formula :=
  bounded 6 5 (bounded 7 5 (.and (Graph.pair 0 6 7) (p.form 5 6 7)))

theorem selectPair_matrix (p : BareRun.Binary) : Matrix false (selectPair p) :=
  .bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Pure.pair_matrix _ _ _) (p.small _ _ _)))

theorem selectPair_fresh (p : BareRun.Binary) : ¬ (selectPair p).free false 2 := by
  intro h
  have t := Pure.pair_slots 0 6 7 2
  have u := p.slots 5 6 7 2
  simp only [selectPair,bounded,bel,free,forall_const] at h
  grind only

theorem selectPair_real (p : BareRun.Binary) :
    (selectPair p).Real V D σ ζ ↔
      ∃ x, Mem V x (σ 5) ∧ ∃ y, Mem V y (σ 5) ∧ Graph.Pair V (σ 0) x y ∧ p.eval V (σ 5) x y := by
  simp (disch := decide) only [selectPair,bounded,bel,Mem,Real,Graph.pair_real,p.read,
    update_self,update_of_ne]

theorem relation (M : Head.Model V) (p : BareRun.Binary) (w : U) :
    ∃ g, ∀ x y, Graph.Entry V g x y ↔ Mem V x w ∧ Mem V y w ∧ p.eval V w x y := by
  obtain ⟨f,hf⟩ := product M w w
  have ax := M.separate (selectPair p) (selectPair_matrix p) (selectPair_fresh p)
    (update (fun _ => f) 5 w) (fun _ _ => False)
  simp (disch := decide) only [selectPair_real,update_self,update_of_ne] at ax
  obtain ⟨g,hg⟩ := ax
  refine ⟨g,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,e⟩
    obtain ⟨_,u,hu,v,hv,q,ok⟩ := (hg z).mp hz
    obtain ⟨rfl,rfl⟩ := e.injective q
    exact ⟨hu,hv,ok⟩
  · rintro ⟨hx,hy,ok⟩
    obtain ⟨z,e⟩ := Image.pair M x y
    exact ⟨z,(hg z).mpr ⟨(hf z).mpr ⟨x,hx,y,hy,e⟩,x,hx,y,hy,e,ok⟩,e⟩

theorem graph (H : HeadData V) (t : ℕ) (p : BareRun.Binary)
    (dom : ∀ x y, V (2*t+2) x y → NatObj V x ∧ NatObj V y)
    (ok : ∀ x y : Num V, p.eval (part V) (NatPlus.wObj H)
      (OldInduction.old H x) (OldInduction.old H y) ↔ Tests V t x y) :
    ∃ g : Old V, ∀ x y, V (2*t+2) x y ↔ Graph.Entry V g.val x y := by
  obtain ⟨g,hg⟩ := relation H.model p (NatPlus.wObj H)
  refine ⟨g,fun x y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨hx,hy⟩ := dom _ _ h
    let a : Num V := ⟨x,hx⟩
    let b : Num V := ⟨y,hy⟩
    exact (Image.entry_part H g (OldInduction.old H a) (OldInduction.old H b)).mp
      ((hg _ _).mpr ⟨NatPlus.mem H a,NatPlus.mem H b,(ok a b).mpr h⟩)
  · intro h
    obtain ⟨hx,hy⟩ := Image.old_coords H g h
    obtain ⟨mx,my,q⟩ := (hg _ _).mp ((Image.entry_part H g ⟨x,hx⟩ ⟨y,hy⟩).mpr h)
    exact (ok ⟨x,(H.numbers _).mpr mx⟩ ⟨y,(H.numbers _).mpr my⟩).mp q

theorem graphs (H : HeadData V) (φ : ℕ → BareRun.Binary)
    (dom : ∀ t x y, V (2*t+2) x y → NatObj V x ∧ NatObj V y)
    (ok : ∀ t (x y : Num V), (φ t).eval (part V) (NatPlus.wObj H)
      (OldInduction.old H x) (OldInduction.old H y) ↔ Tests V t x y) :
    Nonempty (Delta.Graphs V) := by
  choose g hg using fun t => graph H t (φ t) (dom t) (ok t)
  exact ⟨H,fun t => (g t).val,hg⟩

end OmegaY.PTO.Gap.Thin.TestGraphs
