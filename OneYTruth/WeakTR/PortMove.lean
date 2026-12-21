import OneYTruth.WeakTR.PortComparison

/-! Transport of one complete word. Ordinary copies just rename addresses. The heat operation may also raise the cuts bounding real segments. -/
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

def ChangeLetter (K : Class₂ A) (x y : Obj A) :=
  (∃ u v, x = Addr u ∧ y = Addr v ∧ K u v) ∨ ((∀ u, x ≠ Addr u) ∧ y = x)

def MapPart (D K : Class₂ A) (u v : Obj A) :=
  ∃ a b x c d y, u = triple a b x ∧ v = triple c d y ∧ D a c ∧ D b d ∧ ChangeLetter K x y

def Transport (D K : Class₂ A) (f g : Obj A) :=
  ∀ v, mem v g ↔ ∃ u, mem u f ∧ MapPart D K u v

def Single (D : Class₂ A) := ∀ ⦃x y z⦄, D x y → D x z → y = z

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ChangeLetter.off (t : ChangeLetter K x y) (n : ∀ u, x ≠ Addr u) : y = x := by
  rcases t with ⟨u,_,p,_⟩|⟨_,e⟩
  · exact (n u p).elim
  exact e

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ChangeLetter.real (t : ChangeLetter K (Addr x) y) :
    ∃ z, K x z ∧ y = Addr z := by
  rcases t with ⟨u,v,p,h,l⟩|⟨n,_⟩
  · obtain rfl := (pair_split p).2
    exact ⟨_,l,h⟩
  exact (n _ rfl).elim

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem ChangeLetter.single (p : ChangeLetter K x y) (q : ChangeLetter K x z)
    (h : Single K) : y = z := by
  rcases p with ⟨u,v,rfl,rfl,l⟩|⟨n,rfl⟩
  · obtain ⟨z,m,rfl⟩ := q.real
    rw [h l m]
  exact (q.off n).symm

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem MapPart.single (p : MapPart D K x y) (q : MapPart D K x z)
    (h : Single D) (k : Single K) : y = z := by
  obtain ⟨_,_,_,_,_,_,rfl,rfl,a,b,c⟩ := p
  obtain ⟨_,_,_,_,_,_,eq,rfl,a',b',c'⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := triple_inj eq
  rw [h a a',h b b',c.single c' k]

omit s [Nonempty N] [Nonempty R] [Nonempty O] in
theorem Transport.spec (p : Transport D K f g) :
    mem (triple a b x) g ↔ ∃ c d y, mem (triple c d y) f ∧
      D c a ∧ D d b ∧ ChangeLetter K y x := by
  rw [p]
  constructor
  · rintro ⟨_,m,_,_,_,_,_,_,rfl,l,o,h,w⟩
    obtain ⟨rfl,rfl,rfl⟩ := triple_inj l
    exact ⟨_,_,_,m,o,h,w⟩
  rintro ⟨_,_,_,m,o,h,w⟩
  exact ⟨_,m,_,_,_,_,_,_,rfl,rfl,o,h,w⟩

theorem letter_low (k : WRel K) (x₀ : Shown B Γ p) (y₀ : Shown B Γ q) :
    Defined B Γ (fun τ => ChangeLetter K (p τ) (q τ)) := by
  exact (Defined.or (by
      refine exObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine exObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.and (Defined.arithmetic s ((x₀.comp ((m1.trans m2).ground B)).eq ((Expr.const _ (tag₀ A)).pair (h1.comp (m2.ground B)))))
        (Defined.and (Defined.arithmetic s ((y₀.comp ((m1.trans m2).ground B)).eq ((Expr.const _ (tag₀ A)).pair h2)))
        (k (h1.comp (m2.ground B)) h2))))
    (Defined.and (by
        refine allObj s ?_
        intro X3 C3 π3 m3 v3 h3
        exact ((Defined.arithmetic s ((x₀.comp (m3.ground B)).eq ((Expr.const _ (tag₀ A)).pair h3)))).neg)
      (Defined.arithmetic s (y₀.eq x₀))))

theorem map_low (p₀' : WRel D) (k : WRel K) (u₀ : Shown B Γ p) (v₀ : Shown B Γ q) :
    Defined B Γ (fun τ => MapPart D K (p τ) (q τ)) := by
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
    exact (Defined.and (Defined.arithmetic s ((u₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)).pair ((h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)).pair (h3.comp ((m4.trans (m5.trans m6)).ground B))))))
      (Defined.and (Defined.arithmetic s ((v₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)).eq ((h4.comp ((m5.trans m6).ground B)).pair ((h5.comp (m6.ground B)).pair h6))))
      (Defined.and (p₀' (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h4.comp ((m5.trans m6).ground B)))
      (Defined.and (p₀' (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)) (h5.comp (m6.ground B)))
      (letter_low s k (h3.comp ((m4.trans (m5.trans m6)).ground B)) h6))))))

theorem transport (l : WRel D) (q : WRel K) (p : Single D) (k : Single K)
    (w : Word a b f) : ∃ g, IsFinite g ∧ Transport D K f g :=
  SmallSet.finite_image s (J:=MapPart D K) (map_low s l q)
    (fun _ _ _ h i => h.single i p k) w.finite

#print axioms transport
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
