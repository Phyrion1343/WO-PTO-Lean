import OneYTruth.Gap.NameListDef

/-! Uniformly readable size calculations. These use the head's own
models of finite ordinals, addition, and collapse of a strip. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.OldDef
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Function Formula EdgeCode
open BoundedDef (free_lt)
variable {X Y Z : Base → Type} {Γ : Ctx X} {Δ : Ctx Y} {Θ : Ctx Z}
    {P Q : Pred X} {f g u : Var X} {π : Arr Y X} {ρ : Arr Z Y}

open PairLex

variable {U : Type} {V : ℕ → U → U → Prop}
  {σ : ℕ → U} {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop}

def sizeCheck : Formula := .ex 7 (.and edgesForm
  (.all 5 (iffF (bel 5 4) (.ex 0 (SetRank.value 5)))))

theorem sizeCheck_matrix : Matrix false sizeCheck :=
  .exists' _ rfl (.both edge_matrix
    (Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.exists' _ rfl (SetRank.value_matrix _)))))

theorem sizeCheck_real : sizeCheck.Real V D σ ζ ↔ Size V (σ 6) (σ 4) := by
  simp (disch := decide) only [sizeCheck,Size,Real,edge_real,real_all,
    real_iffF,bel,Mem,SetRank.value_real,update_self,update_of_ne]

theorem Def.size (a : Term Γ f) (b : Term Γ g) :
    Def Γ (fun B x => Size (part B.V) (f B x) (g B x)) := by
  refine ⟨_,sizeCheck_matrix,fun i => if i = 6 then f else g,?_,?_⟩
  · intro i _; dsimp only; split <;> assumption
  exact fun _ _ => sizeCheck_real

theorem zero_graph (Γ : Ctx X) : GraphOf Γ (fun B _ => obj B.H (zero B.H)) := by
  have l : Def (up Γ) (fun B z => Val.Empty (part B.V) z.2) :=
    ⟨_,Val.empty_matrix 0,fun _ _ z => z.2,fun _ _ => Term.snd _,fun _ _ => Val.empty_real 0⟩
  refine l.congr fun B z => ?_
  constructor
  · exact fun h => Image.ext B.H.model fun x => iff_of_false (empty B.H x) (h x)
  intro h
  rw [← h]
  exact empty B.H

theorem omega_graph (Γ : Ctx X) : GraphOf Γ (fun B _ => obj B.H (omega B.H)) := by
  have l : Def (up Γ) (fun B z => ∀ t, Mem (part B.V) t z.2 ↔ Val.Finite (part B.V) t) := by
    apply Def.allObj
    intro Y Δ π m v h
    exact (Def.mem h (m (Term.snd _))).iff
      ⟨_,Val.finite_matrix 0,fun _ => v,fun _ _ => h,fun _ _ => Val.finite_real 0⟩
  refine l.congr fun B z => ?_
  have r (t) : Mem (part B.V) t (obj B.H (omega B.H)) ↔ Val.Finite (part B.V) t :=
    ⟨fun h _ e => B.H.omega_head.2 _ e _ h,fun h => h _ B.H.omega_head.1⟩
  exact ⟨fun h => Image.ext B.H.model fun t => (r t).trans (h t).symm,
    fun h => h ▸ r⟩

abbrev Value (Γ : Ctx X) (v : Arr X Ord) := GraphOf Γ (fun B x => obj B.H (v B x))

variable {v w : Arr X Ord}

theorem Value.bindOrd (h : Value Γ v) {R : ∀ B, X B → Ord B → Prop}
    (d : ∀ {Y : Base → Type} {Δ : Ctx Y} (π : Arr Y X), Map Δ Γ π →
      ∀ u : Arr Y Ord, Term Δ (fun B y => obj B.H (u B y)) →
        Def Δ (fun B y => R B (π B y) (u B y))) :
    Def Γ (fun B x => R B x (v B x)) := by
  have p : Def Γ (fun B x => ∃ z : Ord B, obj B.H (v B x) = obj B.H z ∧ R B x z) := by
    apply Def.exOrd
    intro Y Δ π m u a
    exact ((h.comp m).eq a.graph).and (d π m u a)
  exact p.congr fun _ _ => by simp [(obj_inj _).eq_iff]

theorem next_graph (h : Value Γ v) :
    Value Γ (fun B x => next B.H (v B x)) := by
  refine h.fst.bind (R:=fun B z u => Check.Succ (part B.V) u z.2) ?_ |>.congr ?_
  · intro Y Δ π m y t
    exact Def.succ t (m (Term.snd _))
  intro B z
  exact ⟨fun p => Image.ext B.H.model fun x => (succ B.H _ x).trans (p x).symm,fun e => e ▸ succ B.H _⟩

theorem size_graph (a : GraphOf Γ f) (t : ∀ B x, Pairs (part B.V) (f B x))
    (r : ∀ B x, Size (part B.V) (f B x) (g B x)) :
    GraphOf Γ g := by
  have s : Def (up Γ) (fun B z => Size (part B.V) (f B z.1) z.2) :=
    a.fst.bind (R:=fun B z u => Size (part B.V) u z.2)
      (fun _ m _ h => Def.size h (m (Term.snd _)))
  exact s.congr fun B z => ⟨fun h => size_unique B.H.model (t _ _) (r _ _) h,fun e => e ▸ r _ _⟩

theorem set_graph (p : Def (up Γ) (fun B z => Mem (part B.V) z.2 (f B z.1))) :
    GraphOf Γ f := by
  have d : Def (up Γ) (fun B z => ∀ u, Mem (part B.V) u (f B z.1) ↔ Mem (part B.V) u z.2) := by
    apply Def.allObj
    intro Y Δ π m u h
    refine Def.iff ?_ (Def.mem h (m (Term.snd _)))
    refine p.comp (π:=fun B x => ((π B x).1,u B x)) ?_
    rintro _ (rfl|⟨t,rfl⟩)
    · exact h
    exact m (Term.fst t.property)
  exact d.congr fun B z => ⟨fun p => Image.ext B.H.model p,fun e _ => by rw [e]⟩

theorem tagged (a : GraphOf Γ f) (b : GraphOf Γ g) (z : Term Γ u) :
    Def Γ (fun B x => ∃ y, Mem (part B.V) y (f B x) ∧ Graph.Pair (part B.V) (u B x) (g B x) y) := by
  apply Def.exObj
  intro Y Δ π m v h
  exact (h.graph.mem (a.comp m)).and
    (((b.comp m).bind (R:=fun B y t => Graph.Pair (part B.V) (u B (π B y)) t (v B y)))
      fun _ n _ e => Def.pair (n (m z)) e (n h))

theorem add_graph (a : Value Γ v) (b : Value Γ w) :
    Value Γ (fun B x => add B.H (v B x) (w B x)) := by
  apply size_graph (f:=fun B x => sumSet B.H (v B x) (w B x)) _
    (fun B x => (spec B.H _ _).pairs) (fun B x => add_spec B.H _ _)
  apply set_graph
  have one := next_graph (v:=fun B _ => zero B.H) (zero_graph (up Γ))
  exact ((tagged a.fst (zero_graph _) (Term.snd _)).or
    (tagged b.fst one (Term.snd _))).congr fun B z => ((spec B.H _ _).spec _).symm

theorem strip_graph {n : Arr X Number}
    (a : Value Γ v) (b : Term Γ (fun B x => num B (n B x))) :
    Value Γ (fun B x => split B.H (v B x) (n B x)) := by
  let T (B : Base) (x : X B) := (stripSize B.H (omega B.H) (v B x) (cast B.H (n B x))
    (num_lt_omega B.H _)).choose_spec.choose
  have t (B : Base) (x : X B) :
      Strip B.H (omega B.H) (v B x) (cast B.H (n B x)) (T B x) ∧
      Size (part B.V) (T B x) (obj B.H (split B.H (v B x) (n B x))) :=
    (stripSize B.H (omega B.H) (v B x) (cast B.H (n B x)) (num_lt_omega B.H _)).choose_spec.choose_spec
  refine size_graph (f:=T) ?_ (fun B x => (t _ _).1.pairs B.H) (fun B x => (t _ _).2)
  apply set_graph
  have d : Def (up Γ) (fun B z => ∃ i j, Graph.Pair (part B.V) z.2 (obj B.H i) (obj B.H j) ∧
      j < omega B.H ∧ (i < v B z.1 ∨ i = v B z.1 ∧ j < cast B.H (n B z.1))) := by
    apply Def.exOrd
    intro Y Δ π m i p
    apply Def.exOrd
    intro Z Θ ρ l j q
    have y := (m.trans l)
    have r := a.fst.comp y
    exact (Def.pair (y (Term.snd _)) (l p) q).and ((q.graph.mem (omega_graph _)).and
      (((l p).graph.mem r).or ((((l p).graph.eq r).congr (fun B _ => (obj_inj B.H).eq_iff)).and
        (Def.mem q (y b.fst)))))
  exact d.congr fun B z => ((t B z.1).1 _).symm

#print axioms add_graph
#print axioms strip_graph
end OmegaY.PTO.Gap.Thin.HeadClock.OldDef
