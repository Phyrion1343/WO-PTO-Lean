import OneYTruth.WeakTR.HistoryRule

/-! Use the same formula on a bounded set of reals. Its history is now given by a set-sized graph. -/
namespace OneY.WeakTR.Source
open Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap.Aux

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.SetTree (Obj mem num omega numbers V)
open OmegaY.PTO.Gap.SetTree.Build
open OmegaY.PTO.Gap.SetTree.Build.Relative (HC Unary)
namespace Inner
variable {N R O X Y Z : Type} {B : Structure N R O} {A : Numbers B}
set_option maxHeartbeats 650000

open OmegaY.PTO.Gap.SetTree (Term Expr pair elem node)
variable {Γ : Ctx N R O X} {Δ : Ctx N R O Y} {Θ : Ctx N R O Z}
  {π : Y → X} {ρ : Z → Y} {P Q : X → Prop}

variable [Nonempty N] [Nonempty R] [Nonempty O] {c : Bool} (s : Source.Model c B)
  {p q l : X → Obj A} {a b d f i j x y z r t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

variable {φ ψ : Form} {M : Obj A → Prop}

variable {E F : Pred A} {σ τ : Assign A}


variable {v : LocalEnv A}

namespace Stages
variable {D R₀ : Real A} {G : Obj A}


variable {Z : O}

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem history_agrees {n : N} {H : O} (o : Order D R₀ G)
    (h : Earlier B D.val R₀.val Z n H) :
    Agrees L (graph A H) (cut D G (graph A Z) (num A n)) := by
  intro j x a b c
  obtain ⟨m,rfl⟩ := (numbers _ _).mp a
  obtain ⟨r,rfl⟩ := c.name b
  unfold cut unbox
  rw [graph_iff s,h,bits,o.spec,graph_iff s]

def Computes (D : Real A) (G : Obj A) (v : LocalEnv A) (φ : Form) (J : Obj A → Obj A → Prop) :=
  ∀ i x, mem i (omega A) → L x → IsReal x →
    (J i x ↔ mem i (unbox A D) ∧
      eval L (feed D G (slots v) J i) (update (digits v) 0 i)
        (update (short v φ.width) 0 x) φ)

omit [Nonempty N] [Nonempty R] [Nonempty O] in
theorem computes (o : Order D R₀ G) (h : Low φ)
    (z : Solution B D.val R₀.val (program v φ) Z) : Computes D G v φ (graph A Z) := by
  intro i x a b c
  obtain ⟨n,rfl⟩ := (numbers _ _).mp a
  obtain ⟨r,rfl⟩ := c.name b
  obtain ⟨H,u,t⟩ := z n
  rw [graph_iff s,t,unbox,bits]
  refine and_congr Iff.rfl (calls h ?_ ?_ ?_)
  · intro k _
    by_cases e : k = 0
    · simp only [feed,e,update_self]
      exact history_agrees s o u
    simp only [feed,update_of_ne e]
    exact fun _ _ _ _ _ => Iff.rfl
  · exact update_in (M:=fun j => mem j (omega A)) (fun _ => full _ _) _ a
  intro k
  by_cases e : k = 0
  · rw [e,update_self]; exact ⟨b,c⟩
  rw [update_of_ne e]
  exact short_in _ _ _

def step (D : Real A) (G t : Obj A) (v : LocalEnv A) (φ : Form) (F : Pred A)
    (f i x : Obj A) :=
  eval (members t) (feed D G F (Entry f) i)
    (update (digits v) 0 i) (update (short v φ.width) 0 x) φ

theorem step_def (v : LocalEnv A) (o : Order D R₀ G) (h : Low φ) (l : L t)
    (d : ∀ k, Relative.Binary (F k)) : Visible (step D G t v φ F) := by
  intro X Γ f i x a b w
  refine bounded_eval s h
    (e:=fun y => feed D G F (Entry (f y)) (i y))
    (u:=fun y => update (digits v) 0 (i y))
    (v:=fun y => update (short v φ.width) 0 (x y)) ?_ ?_ ?_ l
  · intro k Y Δ π m y z u t
    by_cases e : k = 0
    · simp only [feed,e,update_self]
      exact (Relative.Def.mem u (.const D.property)).and
        ((Relative.Def.entry (.const o.inside) u (b.comp m)).and
          (Relative.Def.entry (a.comp m) u t))
    simp only [feed,update_of_ne e]
    exact d k u t
  · intro k
    by_cases e : k = 0
    · simp only [e,update_self]; exact b
    simp only [update_of_ne e]; exact Relative.Term.const (num_L _ _)
  intro k
  by_cases e : k = 0
  · simp only [e,update_self]; exact w
  simp only [update_of_ne e]; exact Relative.Term.const ((short_in _ _ _).1)

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem fits (l : L t) (m : Skolem.Seed (members t)) (h : Low φ)
    (c : Computes D G v φ J) (r : Correct (feed D G (slots v) J) φ (members t))
    (a : Includes t (short v φ.width))
    (b : ∀ k, k < φ.width → Agrees (members t) (slots v k) (F k)) :
    Fits D G t J (step D G t v φ F) := by
  intro f _ i d p x k u
  have e := subset _ _ _ d
  have n := update_in (M:=fun j => mem j (omega A)) (σ:=digits v) (fun _ => full _ _) 0 e
  have y := a.update 0 k u
  refine (c _ _ e (l.down k) u).trans ((and_iff_right d).trans
    ((r i (seed_num m e) _ _ (fun j => seed_num m (n j)) y.inside).trans
      (calls h ?_ n y)))
  intro j w
  by_cases q : j = 0
  · simp only [feed,q,update_self]
    intro g z _ l₀ a₀
    exact and_congr_right fun v => and_congr_right fun e => p _ v e _ l₀ a₀
  simp only [feed,update_of_ne q]
  exact b j (Aux.F.below_width w)

#print axioms step_def
#print axioms fits
end Stages

end Inner

end OneY.WeakTR.Source
