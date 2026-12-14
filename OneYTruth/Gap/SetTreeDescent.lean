import OneYTruth.Gap.SetTreeVal

/-!
# Strong set induction and a support for all formulas

Strict descent is membership in the transitive closure of a set.
It can be tested by quantifying over transitive supersets. A set
closed under adjunction and containing omega contains every internal
well-formed formula, by induction over this strict descent.
-/
namespace OmegaY.PTO.Gap.SetTree
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Second.Formula

variable {N X Y Z : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

variable {A : Arithmetic W D} {Γ : Ctx D X} {Δ : Ctx D Y}
  {u v w : X → N} {r s : X → R D}

open Thin Reduct

variable {x y z a b f n : Obj A} {p q : X → Obj A}

def Below (x y : Obj A) :=
  ∀ t : Obj A, Head.Trans (V A) t → (∀ u, mem u y → mem u t) → mem x t

theorem Expr.below (a : Expr Γ p) (b : Expr Γ q) :
    Def A Γ (fun x => Below (p x) (q x)) := by
  refine allObj ?_
  intro Y Δ π m t l
  exact l.expr.transitive.imp (((b.comp m).subset l.expr).imp ((a.comp m).mem l.expr))

theorem direct_below (p : mem x y) : Below x y := fun _ _ s => s _ p

theorem Below.trans (p : Below x y) (q : Below y z) : Below x z :=
  fun t h l => p t h (h _ (q t h l))

theorem below_down (p : Below z x) (q : mem y z) : Below y x :=
  (direct_below q).trans p

theorem below_iff (x z : Obj A) :
    Below z x ↔ ∃ y, mem y x ∧ (z = y ∨ Below z y) := by
  constructor
  · intro m
    obtain ⟨b,l,k⟩ := trans_bound x
    have p : Property (fun t => ∃ y, mem y x ∧ (t = y ∨ Below t y)) := by
      intro X Γ t a
      refine exObj ?_
      intro Y Δ π n y w
      exact (w.expr.mem (Expr.const _ x)).and (((a.comp n).eq w.expr).or
        ((a.comp n).below w.expr))
    obtain ⟨d,e⟩ := p.separate b
    have tr : Head.Trans (V A) d := by
      intro u a v h
      obtain ⟨j,y,q,r⟩ := (e _).mp a
      refine (e _).mpr ⟨k _ j _ h,y,q,.inr ?_⟩
      rcases r with rfl|s
      · exact direct_below h
      exact below_down s h
    exact ((e _).mp (m d tr fun u h =>
      (e _).mpr ⟨k _ l _ h,u,h,.inl rfl⟩)).2
  rintro ⟨y,l,rfl|h⟩
  · exact direct_below l
  exact h.trans (direct_below l)

theorem Property.strong {P : Obj A → Prop} (h : Property P)
    (s : ∀ x, (∀ y, Below y x → P y) → P x) : ∀ x, P x := by
  have d : Property (fun x => P x ∧ ∀ y, Below y x → P y) := by
    intro X Γ x a
    refine (h a).and (allObj ?_)
    intro Y Δ π n y b
    exact (b.expr.below (a.comp n)).imp (h b.expr)
  refine fun z => (Property.induct (P := fun x => P x ∧ ∀ y, Below y x → P y) d ?_ z).1
  intro x t
  have l (u) (m : Below u x) : P u := by
    obtain ⟨y,r,e⟩ := (below_iff _ _).mp m
    rcases e with rfl|v
    · exact (t _ r).1
    exact (t _ r).2 _ v
  exact ⟨s _ l,l⟩

theorem pair_down (p : Graph.Pair (V A) z x y) : Below x z ∧ Below y z := by
  have k (w : Obj A) (e : w = x ∨ w = y) : Below w z := by
    obtain ⟨u,a,b⟩ := p.coords.mpr e
    exact (direct_below b).trans (direct_below a)
  exact ⟨k _ (.inl rfl),k _ (.inr rfl)⟩

theorem payload {t : ℕ} {p : Obj A} (h : Parse.Node (V A) f n t p) : Below p f := by
  obtain ⟨b,c,l,r,_⟩ := h
  exact (pair_down r).2.trans (pair_down l).2

theorem numerals {t : ℕ} (h : Check.NatAt (V A) t x) : mem x (omega A) := by
  induction t generalizing x with
  | zero =>
    exact (numbers A _).mpr ⟨_,ext (x := num A A.raw.zero) fun z =>
      iff_of_false (zero A z) (h z)⟩
  | succ t ih =>
    obtain ⟨y,b,s⟩ := h
    obtain ⟨i,rfl⟩ := (numbers _ _).mp (ih b)
    exact (numbers A _).mpr ⟨_,ext (x := num A (A.raw.S i)) fun z =>
      (successor A i z).trans (s z).symm⟩

theorem Closed.parse {t : ℕ} {p : Obj A} (h : Closed b) (w : mem (omega A) b)
    (l : mem n (omega A)) (r : mem p b) (d : Parse.Node (V A) f n t p) : mem f b := by
  obtain ⟨a,c,u,v,e⟩ := d
  rw [pair_iff.mp u,pair_iff.mp v]
  exact h.pair (h.trans _ w _ l) (h.pair (h.trans _ w _ (numerals e)) r)

theorem Closed.formula (h : Closed b) (w : mem (omega A) b)
    (d : Parse.Well (V A) f n) : mem f b := by
  obtain ⟨_,g,l,r⟩ := d
  have k : Property (fun y => mem y g → mem y b) :=
    fun a => (a.mem (Expr.const _ g)).imp (a.mem (Expr.const _ b))
  refine Property.strong (P := fun y => mem y g → mem y b) k ?_ f l
  intro z t m
  obtain ⟨n,p,u,q⟩ := r _ m
  have v := u _ (least A).1
  rcases q with ⟨e,i,j,c,mi,mj⟩|⟨e,a,_⟩|⟨e,i,j,c,⟨mi,_⟩,mj,_⟩|⟨e,_,_,a,_⟩
  · have mn := h.trans _ w n v
    have mp : mem p b := (pair_iff.mp c).symm ▸ h.pair (h.trans _ mn _ mi) (h.trans _ mn _ mj)
    exact e.elim (h.parse w v mp) (h.parse w v mp)
  · exact h.parse w v (t _ (payload e) a) e
  · have e₁ := t _ ((pair_down c).1.trans (payload e)) mi
    have e₂ := t _ ((pair_down c).2.trans (payload e)) mj
    exact h.parse w v ((pair_iff.mp c).symm ▸ h.pair e₁ e₂) e
  exact h.parse w v (t _ (payload e) a) e

#print axioms Property.strong
#print axioms Closed.formula

end OmegaY.PTO.Gap.SetTree
