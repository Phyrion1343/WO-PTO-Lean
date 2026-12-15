import OneYTruth.BareGap.Triple
import OneYTruth.Gap.AuxCompile

/-! Interpret both kinds of variables by old objects. Slots zero and one keep the original clock throughout the evaluation. -/
namespace OmegaY.PTO.Gap.Aux.Joint
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Diagram Point Link Obj elem Edge Bisim Same)
variable {r : ℕ} {N R O : Type}
  {B : Frame 0 (r+1) 3 N R O} {S : Signature 0 (r+1) 3}
  {A : SetTree.Arithmetic B.test B.sets}

namespace Packed
variable {v : Val N R O}

def ev (x : ℕ) := 2*x+2
def od (x : ℕ) := 2*x+3

def ports (u : Keys 1 ℕ) (x i : ℕ) : ℕ :=
  if i = 0 then od (u 0) else if i = 1 then od (u 1) else
  if i = 2 then ev x else if i = 3 then 0 else 1

def run (L : F 0 (r+1) 3) : Script.Form 1 → F 0 (r+1) 3
  | .bot => F.bot
  | .eq x y => eqAt (ev x) (ev y)
  | .mem x y => belong.rename (Script.Form.args (ev x) (ev y))
  | .atRank x o => eqAt (ev x) (od o)
  | .old u x => L.rename ⟨ports u x,ports u x,id⟩
  | .imp p q => (run L p).imp (run L q)
  | .someSet x p => setAt (ev x) (run L p)
  | .someOrd x p => setAt (od x) (run L p)

theorem regular.keep {x : Obj A} {j k : ℕ} {p : Point A} {c : R}
    (a : regular B v j x) (h : j ≠ k) :
    regular B (bind v k p.root c) j x := by
  simpa only [regular,represents,bind,update_of_ne h] using a

theorem extend {f : ℕ → ℕ} (hf : Injective f) {σ : ℕ → Obj A}
    (l : ∀ j, regular B v (f j) (σ j)) (i : ℕ) (p : Point A) (c : R)
    (g : Ranking.names B p.graph.rel c) :
    ∀ j, regular B (bind v (f i) p.root c) (f j) (update σ i (elem p) j) := by
  intro j
  by_cases e : j = i
  · subst j
    exact ⟨p,by simp [bind,represents,g]⟩
  rw [update_of_ne e]
  exact (l j).keep (hf.ne e)

def Probe (B : Frame 0 (r+1) 3 N R O) {A : SetTree.Arithmetic B.test B.sets}
    (L : F 0 (r+1) 3) (d e : O) (t : Keys 1 (Obj A))
    (J : Lex (Keys 1 (Obj A)) → Obj A → Prop) :=
  ∀ (w : Val N R O) (x : Vec (Obj A)), w.ord 1 = d → w.ord 2 = e →
    regular B w 3 (t 0) → regular B w 4 (t 1) →
    (∀ j : Fin 3, regular B w j.val (x j)) →
    (B.holds w L ↔ J (toLex ![x 0,x 1]) (x 2))

theorem correct {L : F 0 (r+1) 3} {d e : O} {t : Keys 1 (Obj A)}
    {J : Lex (Keys 1 (Obj A)) → Obj A → Prop} (h : Probe B L d e t J)
    (q : Script.Form 1) {σ τ : ℕ → Obj A} (hd : v.ord 1 = d) (he : v.ord 2 = e)
    (a : regular B v 0 (t 0)) (b : regular B v 1 (t 1))
    (l : ∀ i, regular B v (ev i) (σ i)) (g : ∀ i, regular B v (od i) (τ i)) :
    B.holds v (run L q) ↔ q.eval SetTree.mem id J σ τ := by
  induction q generalizing v σ τ with
  | bot => rfl
  | eq x y => exact eqAt_spec (l x) (l y)
  | mem x y =>
    rw [run,F.rename_spec,Script.Form.eval]
    apply exactMem
    · simpa [regular,represents,Script.Form.args,Val.subst] using l x
    simpa [regular,represents,Script.Form.args,Val.subst] using l y
  | atRank x o => exact eqAt_spec (l x) (g o)
  | old u x =>
    rw [run,F.rename_spec,Script.Form.eval]
    have z : τ ∘ u = ![τ (u 0),τ (u 1)] := by funext j; fin_cases j <;> rfl
    rw [z]
    apply h (v.subst ⟨ports u x,ports u x,id⟩) ![τ (u 0),τ (u 1),σ x] hd he a b
    intro j
    fin_cases j
    · exact g (u 0)
    · exact g (u 1)
    exact l x
  | imp p q i j => exact imp_congr (i hd he a b l g) (j hd he a b l g)
  | someSet x q ih =>
    rw [run,setAt_iff A,Script.Form.eval]
    have f (p : Point A) (c : R) (k : Ranking.names B p.graph.rel c) :=
      ih (v:=bind v (ev x) p.root c) hd he (a.keep (by unfold ev; omega))
        (b.keep (by unfold ev; omega)) (extend (by unfold Injective ev; omega) l x p c k)
        (fun j => (g j).keep (by unfold od ev; omega))
    constructor
    · rintro ⟨p,c,k,y⟩
      exact ⟨elem p,(f p c k).mp y⟩
    rintro ⟨z,y⟩
    obtain ⟨p,rfl⟩ := SetTree.points z
    obtain ⟨c,k⟩ := Ranking.exists_name (B:=B) p.graph.rel
    exact ⟨p,c,k,(f p c k).mpr y⟩
  | someOrd x q ih =>
    rw [run,setAt_iff A,Script.Form.eval]
    have f (p : Point A) (c : R) (k : Ranking.names B p.graph.rel c) :=
      ih (v:=bind v (od x) p.root c) hd he (a.keep (by unfold od; omega))
        (b.keep (by unfold od; omega)) (fun j => (l j).keep (by unfold ev od; omega))
        (extend (by unfold Injective od; omega) g x p c k)
    constructor
    · rintro ⟨p,c,k,y⟩
      exact ⟨elem p,(f p c k).mp y⟩
    rintro ⟨z,y⟩
    obtain ⟨p,rfl⟩ := SetTree.points z
    obtain ⟨c,k⟩ := Ranking.exists_name (B:=B) p.graph.rel
    exact ⟨p,c,k,(f p c k).mpr y⟩

#print axioms correct
end Packed
end OmegaY.PTO.Gap.Aux.Joint
