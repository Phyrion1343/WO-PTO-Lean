import OneYTruth.WeakTR.PortSingleLowRows

/-! Coding the ground table and tail table as a single internal predicate. -/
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

variable [Nonempty N] [Nonempty R] [Nonempty O] (s : Source.Model true B)
  {p q l : X → Obj A} {a b d f i j x y z rₛ t : Obj A}
include s

open Reduct SetTree.Build.Skolem
open SetTree (Below)
variable {J K : Obj A → Obj A → Prop}

namespace Countable
variable {U V W : R} {u' v' w' : X → R} {n oₛ : X → N}

namespace Play
variable {F G : N → Obj A} {H : X → Class₂ A}

variable {S : Obj A → Prop} {D L : Class₂ A}
open Spacing (IsOrd)

namespace Ports
variable {c e g k u v w Z₀ : Obj A}
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Segments
open Lengths Seal
open SetTree (IsFinite)
variable {m r m' r' e' i' j' k' a' b' c' d' f' g' : Obj A} {α β γ δ ε ζ : X → Obj A}

variable {h h' u' v' w' s₀ s₁ t₀ t₁ : Obj A}

variable {lib good scene top key out out' base : Obj A}

namespace Forest
variable {p₀ p₁ p₂ v₀ v₁ v₂ t₂ t₃ x' y' z' : Obj A}

variable {n₀ n₁ d₀ d₁ f₀' f₁' W₀ W₁ W₂ : Obj A}

variable {l₀ l₁ l₂ l₃ p₃ p₄ i₀ i₁ j₀ j₁ z₀ z₁ z₂ s₂ s₃ : Obj A}

namespace Packets
open Local.Diagram (slot slot_lt below_slot numeral_ord digit)
variable {m'₀ k₀ : ℕ} {U₀ U₁ U₂ : ℕ → Obj A}

open Spacing Prices
open Script.Internal
variable (ht₀ : ModelOf numberTruth B.test B.sets) {ι₀ ι₁ ι₂ : N}

variable {M : ℕ}
namespace Actual.Base
section
def Topped (M : ℕ) (ι : N) (K D J : Class₂ A) (d p f l a : Obj A) :=
  Matches ht₀ M ι D d p f l ∧ Stock ht₀ M ι K D J l a ∧
    ∀ i y, D i y → mem y a

def Mounted (M : ℕ) (ι : N) (K : Class₂ A) (z a : Obj A) :=
  ∃ g h d p f l, z = Diagram d p f l ∧
    Topped ht₀ M ι K (lookup g) (lookup h) d p f l a

variable {ht₀ : ModelOf numberTruth B.test B.sets}

theorem Topped.mount (p : Topped ht₀ M ι₀ K D J d p₀ f l₀ a)
    (low : WRel D) (tab : WRel J) :
    Mounted ht₀ M ι₀ K (Diagram d p₀ f l₀) a := by
  obtain ⟨g,h⟩ := table s (J:=D) low d (width ht₀ A M ι₀)
  have eq : lookup g = D := by
    funext i x
    exact propext ((h i x).trans ⟨fun q => q.2.2,fun q =>
      ⟨(p.1.ends q).1,(p.1.ends q).2.2,q⟩⟩)
  obtain ⟨t,k⟩ := SetTree.product_bound (omega A) (omega A)
  obtain ⟨w,r⟩ := table s (J:=J) tab (width ht₀ A M ι₀) t
  have eq' : lookup w = J := by
    funext x v
    apply propext
    refine (r x v).trans ⟨fun q => q.2.2,?_⟩
    intro q
    obtain ⟨_,_,_,_,rfl,z,_,u,_⟩ := p.2.1.read q
    exact ⟨(p.1.ends z).2.2,k _ _ ((omega_ord _).1 _ (full _ _) _ u.within)
      (u.bounds.2.2.up (omega_ord _) (full _ _)),q⟩
  exact ⟨g,w,_,_,_,_,rfl,by rw [eq,eq'];exact p⟩

theorem result_iff : ResultBoard ht₀ M ι₀ K z ↔
    Mounted ht₀ M ι₀ K z (width ht₀ A M ι₀) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,low,tab,rfl,mt,v⟩
    exact Topped.mount s ⟨mt,v,fun _ _ t => (mt.ends t).2.2⟩ low tab
  rintro ⟨_,_,_,_,_,_,rfl,mt,v,_⟩
  exact ⟨_,_,_,_,_,_,known_table s _,known_table s _,rfl,mt,v⟩
end

section
open Local.Diagram.Static.Rows
theorem match_def (M : ℕ) (nK : Known B Γ n) (g₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (w₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => (Frame (q τ) (l τ) (α τ) (β τ) ∧ Single (lookup (p τ)) ∧ (∀ i x, lookup (p τ) i x → mem i (q τ) ∧ Le (slot A 3) x ∧ mem x (γ τ)) ∧ (∀ i, mem i (q τ) → ∃ x, lookup (p τ) i x) ∧ (∀ i j x y, lookup (p τ) i x → lookup (p τ) j y → (mem i j ↔ mem x y)) ∧ (∀ i x y, lookup (p τ) i x → (Leg M (n τ) (zero A) x y ↔ ChildOf (lookup (p τ)) (l τ) i y)) ∧ (∀ i x, lookup (p τ) i x → ReadColumn ht₀ M (n τ) (lookup (p τ)) (α τ) (β τ) i x))) := by
  exact (Defined.and (frame_low s d₀ p₀ f₀ l₀)
    (Defined.and (single_def s g₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (Defined.and (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (d₀.comp ((m1.trans m2).ground B))))
          (Defined.and (le_def s (Expr.const _ (slot A 3)) h2)
          (Defined.arithmetic s (h2.mem (w₀.comp ((m1.trans m2).ground B))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      exact (Defined.imp (Defined.arithmetic s (h3.mem (d₀.comp (m3.ground B))))
        (by
          refine exObj s ?_
          intro X4 C4 π4 m4 v4 h4
          exact (Defined.arithmetic s ((g₀.comp ((m3.trans m4).ground B)).entry (h3.comp (m4.ground B)) h4)))))
    (Defined.and (by
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      refine allObj s ?_
      intro X6 C6 π6 m6 v6 h6
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m5.trans (m6.trans (m7.trans m8))).ground B)).entry (h5.comp ((m6.trans (m7.trans m8)).ground B)) (h7.comp (m8.ground B))))
        (Defined.imp (Defined.arithmetic s ((g₀.comp ((m5.trans (m6.trans (m7.trans m8))).ground B)).entry (h6.comp ((m7.trans m8).ground B)) h8))
        (Defined.iff (Defined.arithmetic s ((h5.comp ((m6.trans (m7.trans m8)).ground B)).mem (h6.comp ((m7.trans m8).ground B))))
          (Defined.arithmetic s ((h7.comp (m8.ground B)).mem h8))))))
    (Defined.and (by
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m9.trans (m10.trans m11)).ground B)).entry (h9.comp ((m10.trans m11).ground B)) (h10.comp (m11.ground B))))
        (Defined.iff (leg_def s M (nK.comp (m9.trans (m10.trans m11))) (Expr.const _ (zero A)) (h10.comp (m11.ground B)) h11)
          (Defined.or (Defined.and (rootAt_def s (p₀.comp ((m9.trans (m10.trans m11)).ground B)) (h9.comp ((m10.trans m11).ground B)))
              (Defined.arithmetic s (h11.eq (Expr.const _ (zero A)))))
            (by
              refine exObj s ?_
              intro X12 C12 π12 m12 v12 h12
              exact (Defined.and (Defined.arithmetic s ((p₀.comp ((m9.trans (m10.trans (m11.trans m12))).ground B)).entry (h9.comp ((m10.trans (m11.trans m12)).ground B)) h12))
                (Defined.arithmetic s ((g₀.comp ((m9.trans (m10.trans (m11.trans m12))).ground B)).entry h12 (h11.comp (m12.ground B))))))))))
    (by
      refine allObj s ?_
      intro X13 C13 π13 m13 v13 h13
      refine allObj s ?_
      intro X14 C14 π14 m14 v14 h14
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m13.trans m14).ground B)).entry (h13.comp (m14.ground B)) h14))
        (column_def s ht₀ M (nK.comp (m13.trans m14)) (g₀.comp ((m13.trans m14).ground B)) (f₀.comp ((m13.trans m14).ground B)) (l₀.comp ((m13.trans m14).ground B)) (h13.comp (m14.ground B)) h14)))))))))

theorem matches_def (M : ℕ) (nK : Known B Γ n)
    (g₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α)
    (l₀ : Shown B Γ β) (w₀ : Shown B Γ γ) (ww : ∀ z, γ z = width ht₀ A M (n z)) :
    Defined B Γ (fun τ => Matches ht₀ M (n τ) (lookup (p τ)) (q τ) (l τ) (α τ) (β τ)) := by
  refine (match_def s ht₀ M nK g₀ d₀ p₀ f₀ l₀ w₀).congr ?_
  intro z
  rw [ww]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,fun v => c _ _ v,d,fun u v => e _ _ _ _ u v,fun u => f _ _ _ u,fun u => g _ _ u⟩,
    fun v => ⟨v.frm,v.single,fun _ _ => v.ends,v.all,fun _ _ _ _ => v.order,fun _ _ _ => v.bottom,fun _ _ => v.rows⟩⟩
end

section
open Local.Diagram.Static.Rows
theorem stock_test (M : ℕ) (nK : Known B Γ n) (bk : WRel K) (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => (Single (lookup (q τ)) ∧
      (∀ x v, lookup (q τ) x v → ∃ a e i m, v = pair a e ∧ lookup (p τ) i x ∧ MarkAt (l τ) i m ∧
        Receipt ht₀ M (n τ) K x a e m ∧ Le e (α τ)) ∧
      (∀ i x m, lookup (p τ) i x → MarkAt (l τ) i m → m ≠ zero A → ∃ v, lookup (q τ) x v) ∧
      (∀ y, Le (slot A 3) y → mem y (α τ) → (∃ i, lookup (p τ) i y) ∨ HiddenAt (lookup (q τ)) y))) := by
  exact (Defined.and (single_def s h₀)
    (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h₀.comp ((m1.trans m2).ground B)).entry (h1.comp (m2.ground B)) h2))
        (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          refine exObj s ?_
          intro X4 C4 π4 m4 v4 h4
          refine exObj s ?_
          intro X5 C5 π5 m5 v5 h5
          refine exObj s ?_
          intro X6 C6 π6 m6 v6 h6
          exact (Defined.and (Defined.arithmetic s ((h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).eq ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair (h4.comp ((m5.trans m6).ground B)))))
            (Defined.and (Defined.arithmetic s ((g₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).entry (h5.comp (m6.ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B))))
            (Defined.and (markAt_def s (l₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h5.comp (m6.ground B)) h6)
            (Defined.and (receipt_def s ht₀ M bk (nK.comp (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6)))))) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h4.comp ((m5.trans m6).ground B)) h6)
            (le_def s (h4.comp ((m5.trans m6).ground B)) (u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B))))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X7 C7 π7 m7 v7 h7
      refine allObj s ?_
      intro X8 C8 π8 m8 v8 h8
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      exact (Defined.imp (Defined.arithmetic s ((g₀.comp ((m7.trans (m8.trans m9)).ground B)).entry (h7.comp ((m8.trans m9).ground B)) (h8.comp (m9.ground B))))
        (Defined.imp (markAt_def s (l₀.comp ((m7.trans (m8.trans m9)).ground B)) (h7.comp ((m8.trans m9).ground B)) h9)
        (Defined.imp ((Defined.arithmetic s (h9.eq (Expr.const _ (zero A))))).neg
        (by
          refine exObj s ?_
          intro X10 C10 π10 m10 v10 h10
          exact (Defined.arithmetic s ((h₀.comp ((m7.trans (m8.trans (m9.trans m10))).ground B)).entry (h8.comp ((m9.trans m10).ground B)) h10)))))))
    (by
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      exact (Defined.imp (le_def s (Expr.const _ (slot A 3)) h11)
        (Defined.imp (Defined.arithmetic s (h11.mem (u₀.comp (m11.ground B))))
        (Defined.or (by
            refine exObj s ?_
            intro X12 C12 π12 m12 v12 h12
            exact (Defined.arithmetic s ((g₀.comp ((m11.trans m12).ground B)).entry h12 (h11.comp (m12.ground B)))))
          (by
            refine exObj s ?_
            intro X13 C13 π13 m13 v13 h13
            refine exObj s ?_
            intro X14 C14 π14 m14 v14 h14
            refine exObj s ?_
            intro X15 C15 π15 m15 v15 h15
            exact (Defined.and (Defined.arithmetic s ((h₀.comp ((m11.trans (m13.trans (m14.trans m15))).ground B)).entry (h13.comp ((m14.trans m15).ground B)) ((h14.comp (m15.ground B)).pair h15)))
              (Defined.and (le_def s (h14.comp (m15.ground B)) (h11.comp ((m13.trans (m14.trans m15)).ground B)))
              (Defined.arithmetic s ((h11.comp ((m13.trans (m14.trans m15)).ground B)).mem h15))))))))))))

theorem stock_def (M : ℕ) (nK : Known B Γ n) (bk : WRel K)
    (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Stock ht₀ M (n τ) K (lookup (p τ)) (lookup (q τ)) (l τ) (α τ)) := by
  refine (stock_test s ht₀ M nK bk g₀ h₀ l₀ u₀).congr ?_
  intro z
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,fun v => b _ _ v,fun u => c _ _ _ u,fun u => d _ u⟩,
    fun v => ⟨v.single,fun _ _ => v.read,fun _ _ _ => v.charge,fun _ => v.cover⟩⟩
end

section
open Local.Diagram.Static.Rows
theorem match_at (M : ℕ) (nK : Known B Γ n)
    (g₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α)
    (l₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Matches ht₀ M (n τ) (lookup (p τ)) (q τ) (l τ) (α τ) (β τ)) := by
  let P := fun (τ : X) (j₀ : N) => (Frame (q τ) (l τ) (α τ) (β τ) ∧ Single (lookup (p τ)) ∧ (∀ i x, lookup (p τ) i x → mem i (q τ) ∧ Le (slot A 3) x ∧ mem x (num A j₀)) ∧ (∀ i, mem i (q τ) → ∃ x, lookup (p τ) i x) ∧ (∀ i j x y, lookup (p τ) i x → lookup (p τ) j y → (mem i j ↔ mem x y)) ∧ (∀ i x y, lookup (p τ) i x → (Leg M (n τ) (zero A) x y ↔ ChildOf (lookup (p τ)) (l τ) i y)) ∧ (∀ i x, lookup (p τ) i x → ReadColumn ht₀ M (n τ) (lookup (p τ)) (α τ) (β τ) i x))
  have t : Defined B Γ (fun z => P z ((widthNo ht₀ M).app (n z))) := by
    refine (nK.apply (widthNo ht₀ M)).use (P:=P) ?_
    intro Y Δ π i r v
    have h := r.ground B
    exact match_def s ht₀ M (nK.comp r) (g₀.comp h) (d₀.comp h) (p₀.comp h)
      (f₀.comp h) (l₀.comp h) (Expr.num A v)
  refine t.congr ?_
  intro z
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,fun v => c _ _ v,d,fun u v => e _ _ _ _ u v,fun u => f _ _ _ u,fun u => g _ _ u⟩,
    fun v => ⟨v.frm,v.single,fun _ _ => v.ends,v.all,fun _ _ _ _ => v.order,fun _ _ _ => v.bottom,fun _ _ => v.rows⟩⟩

theorem stock_at (M : ℕ) (bk : WRel K) (nK : Known B Γ n)
    (g₀ : Shown B Γ p) (h₀ : Shown B Γ q) (l₀ : Shown B Γ l) (u₀ : Shown B Γ α) :
    Defined B Γ (fun τ => Stock ht₀ M (n τ) K (lookup (p τ)) (lookup (q τ)) (l τ) (α τ)) :=
  stock_def s ht₀ M nK bk g₀ h₀ l₀ u₀

theorem mounted_def (M : ℕ) (nK : Known B Γ n) (bk : WRel K) (z₀ : Shown B Γ p) (a₀ : Shown B Γ q) :
    Defined B Γ (fun τ => Mounted ht₀ M (n τ) K (p τ) (q τ)) := by
  exact (by
    refine exObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine exObj s ?_
    intro X2 C2 π2 m2 v2 h2
    refine exObj s ?_
    intro X3 C3 π3 m3 v3 h3
    refine exObj s ?_
    intro X4 C4 π4 m4 v4 h4
    refine exObj s ?_
    intro X5 C5 π5 m5 v5 h5
    refine exObj s ?_
    intro X6 C6 π6 m6 v6 h6
    exact (Defined.and (Defined.arithmetic s ((z₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h3.comp ((m4.trans (m5.trans m6)).ground B)).pair ((h4.comp ((m5.trans m6).ground B)).pair ((h5.comp (m6.ground B)).pair h6)))))
      (Defined.and (match_at s ht₀ M (nK.comp (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6)))))) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h4.comp ((m5.trans m6).ground B)) (h5.comp (m6.ground B)) h6)
      (Defined.and (stock_at s ht₀ M bk (nK.comp (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6)))))) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) h6 (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)))
      (by
        refine allObj s ?_
        intro X7 C7 π7 m7 v7 h7
        refine allObj s ?_
        intro X8 C8 π8 m8 v8 h8
        exact (Defined.imp (Defined.arithmetic s ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8)))))).ground B)).entry (h7.comp (m8.ground B)) h8))
          (Defined.arithmetic s (h8.mem (a₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans (m7.trans m8))))))).ground B))))))))))
end


end Actual.Base

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
