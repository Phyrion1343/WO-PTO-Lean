import OneYTruth.WeakTR.PortRowEnds

/-! §4.2 and §4.3. Ordinary local columns, the two possible kinds of row ends, and the direction of high chains. -/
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

variable {homes reds homes' reds' tickets tickets' : Obj A}

/-- homes records the local ordinary points, reds is its red subset.
The other ordinary points are foreign. No shape test assigns a color. -/
def LocalAt (b f l y : Obj A) :=
  Kind l y (normal A) ∧
    (∃ v n, SizeAt f y v ∧ mem n (omega A) ∧ Plus b n v) ∧
    (∀ i w z, lookup f y w → AtPos w i z →
      (∃ x, z = Addr x) ∨ (SizeAt f y b ∧ (z = star A ∨ i = tag₁ A ∧ z = head A)))

def EndsAt (b f homes reds y : Obj A) :=
  (∀ i, Span (zero A) b i → LowStop f i y) ∧
  ∀ i, mem b i → HasPlace f i y → ∃ x, Peak f i y x ∧ mem x homes ∧
    (mem y reds → mem x reds)

def LocalRows (b d f l homes reds : Obj A) :=
  (∀ y, mem y reds → mem y homes) ∧
  (∀ y, mem y homes → mem y d ∧ LocalAt b f l y ∧ EndsAt b f homes reds y) ∧
  ∀ y x i, Ordinary l y → Link f i y x → ¬mem i b → (mem y homes ↔ mem x homes)

theorem localAt_low (b₀ : Shown B Γ p) (f₀ : Shown B Γ q) (l₀ : Shown B Γ l) (y₀ : Shown B Γ α) :
    Defined B Γ (fun τ => LocalAt (p τ) (q τ) (l τ) (α τ)) := by
  exact (Defined.and (kind_def s l₀ y₀ (Expr.const _ (normal A)))
    (Defined.and (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (sizeAt_def s (f₀.comp ((m1.trans m2).ground B)) (y₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
        (Defined.and (Defined.arithmetic s (h2.mem (Expr.const _ (omega A))))
        (plus_low s (b₀.comp ((m1.trans m2).ground B)) h2 (h1.comp (m2.ground B))))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (Defined.arithmetic s ((f₀.comp ((m3.trans (m4.trans m5)).ground B)).entry (y₀.comp ((m3.trans (m4.trans m5)).ground B)) (h4.comp (m5.ground B))))
        (Defined.imp (pos_def s (h4.comp (m5.ground B)) (h3.comp ((m4.trans m5).ground B)) h5)
        (Defined.or (by
            refine exObj s ?_
            intro X6 C6 π6 m6 v6 h6
            exact (Defined.arithmetic s ((h5.comp (m6.ground B)).eq ((Expr.const _ (tag₀ A)).pair h6))))
          (Defined.and (sizeAt_def s (f₀.comp ((m3.trans (m4.trans m5)).ground B)) (y₀.comp ((m3.trans (m4.trans m5)).ground B)) (b₀.comp ((m3.trans (m4.trans m5)).ground B)))
            (Defined.or (Defined.arithmetic s (h5.eq (Expr.const _ (star A))))
              (Defined.and (Defined.arithmetic s ((h3.comp ((m4.trans m5).ground B)).eq (Expr.const _ (tag₁ A))))
                (Defined.arithmetic s (h5.eq (Expr.const _ (head A)))))))))))))

theorem endsAt_low (b₀ : Shown B Γ p) (f₀ : Shown B Γ q) (h₀ : Shown B Γ l) (r₀ : Shown B Γ α) (y₀ : Shown B Γ β) :
    Defined B Γ (fun τ => EndsAt (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (span_def s (Expr.const _ (zero A)) (b₀.comp (m1.ground B)) h1)
        (lowStop_low s (f₀.comp (m1.ground B)) h1 (y₀.comp (m1.ground B)))))
    (by
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((b₀.comp (m2.ground B)).mem h2))
        (Defined.imp (place_low s (f₀.comp (m2.ground B)) h2 (y₀.comp (m2.ground B)))
        (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          exact (Defined.and (peak_low s (f₀.comp ((m2.trans m3).ground B)) (h2.comp (m3.ground B)) (y₀.comp ((m2.trans m3).ground B)) h3)
            (Defined.and (Defined.arithmetic s (h3.mem (h₀.comp ((m2.trans m3).ground B))))
            (Defined.imp (Defined.arithmetic s ((y₀.comp ((m2.trans m3).ground B)).mem (r₀.comp ((m2.trans m3).ground B))))
              (Defined.arithmetic s (h3.mem (r₀.comp ((m2.trans m3).ground B))))))))))))

theorem localRows_low (b₀ : Shown B Γ p) (d₀ : Shown B Γ q) (f₀ : Shown B Γ l) (l₀ : Shown B Γ α) (h₀ : Shown B Γ β) (r₀ : Shown B Γ γ) :
    Defined B Γ (fun τ => LocalRows (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      exact (Defined.imp (Defined.arithmetic s (h1.mem (r₀.comp (m1.ground B))))
        (Defined.arithmetic s (h1.mem (h₀.comp (m1.ground B))))))
    (Defined.and (by
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s (h2.mem (h₀.comp (m2.ground B))))
        (Defined.and (Defined.arithmetic s (h2.mem (d₀.comp (m2.ground B))))
          (Defined.and (localAt_low s (b₀.comp (m2.ground B)) (f₀.comp (m2.ground B)) (l₀.comp (m2.ground B)) h2)
          (endsAt_low s (b₀.comp (m2.ground B)) (f₀.comp (m2.ground B)) (h₀.comp (m2.ground B)) (r₀.comp (m2.ground B)) h2)))))
    (by
      refine allObj s ?_
      intro X3 C3 π3 m3 v3 h3
      refine allObj s ?_
      intro X4 C4 π4 m4 v4 h4
      refine allObj s ?_
      intro X5 C5 π5 m5 v5 h5
      exact (Defined.imp (ordinary_def s (l₀.comp ((m3.trans (m4.trans m5)).ground B)) (h3.comp ((m4.trans m5).ground B)))
        (Defined.imp (link_def s (f₀.comp ((m3.trans (m4.trans m5)).ground B)) h5 (h3.comp ((m4.trans m5).ground B)) (h4.comp (m5.ground B)))
        (Defined.imp ((Defined.arithmetic s (h5.mem (b₀.comp ((m3.trans (m4.trans m5)).ground B))))).neg
        (Defined.iff (Defined.arithmetic s ((h3.comp ((m4.trans m5).ground B)).mem (h₀.comp ((m3.trans (m4.trans m5)).ground B))))
          (Defined.arithmetic s ((h4.comp (m5.ground B)).mem (h₀.comp ((m3.trans (m4.trans m5)).ground B)))))))))))


section
omit s [Nonempty N] [Nonempty R] [Nonempty O]

theorem LocalAt.length_le (p : LocalAt b f l₀ y) (src : HasWords f d)
    (w : SizeAt f y v) : Le b v := by
  obtain ⟨_,_,m,_,q⟩ := p.2.1
  obtain rfl := m.unique src w
  exact q.le

theorem LocalAt.tall (p : LocalAt b f l₀ y) (src : HasWords f d)
    (h : HeightAt f y c) : mem b c := by
  obtain ⟨o,_,w,q⟩ := h
  exact (p.length_le src w).up o q.1

theorem LocalAt.real_above (p : LocalAt b f l₀ y) (src : HasWords f d)
    (m : mem b i) (u : lookup f y w) (q : AtPos w i z) : ∃ x, z = Addr x := by
  refine (p.2.2 _ _ _ u q).resolve_right ?_
  rintro ⟨⟨_,l,h⟩,_⟩
  obtain rfl := src.1 _ _ _ u l
  obtain ⟨_,_,e⟩ := q
  exact opposite h.finish (h.span e).2 m

theorem SizeAt.place (u : SizeAt f y v) (p : Span (zero A) v i) : HasPlace f i y := by
  obtain ⟨_,l,h⟩ := u
  obtain ⟨_,t⟩ := h.find p
  exact ⟨_,_,l,t⟩
end

#print axioms localRows_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
