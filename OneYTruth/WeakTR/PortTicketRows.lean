import OneYTruth.WeakTR.PortBlueCone

/-! §5.1. Each high ticket is stored together with its cumulative right endpoint. Positions up to A retain their original coordinates. -/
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
variable {op cost C₀ C₁ : Class₂ A} {T cap Θ₀ Θ₁ bound high m₀ m₁ t₄ t₅ : Obj A}
variable {homes reds homes' reds' tickets tickets' : Obj A}
variable {η ι θ χ μ ν ξ : X → Obj A}


def Tick (tickets y i m v : Obj A) := lookup tickets (pair y i) (pair m v)

def Coord (b tickets y i v : Obj A) :=
  (Le i b ∧ v = i) ∨ (mem b i ∧ ∃ m, Tick tickets y i m v)

def Booked (op : Class₂ A) (b f homes tickets r cap : Obj A) :=
  ∀ y i, mem y homes → mem b i → HasPlace f i y →
    ∃ m v, Tick tickets y i m v ∧ mem m r ∧ mem v cap ∧
      (∃ j w, Register.Later j i ∧ Coord b tickets y j w ∧ op m (pair w v)) ∧
      ∀ a u, Tick tickets y i a u → a = m ∧ u = v

def Covers (cost : Class₂ A) (n : ℕ) (b d p f l homes reds tickets : Obj A) :=
  ∀ y i m v x, mem y homes → mem b i → HasPlace f i y → Tick tickets y i m v →
    Peak f i y x → (¬mem x reds → m = zero A) ∧
      ∀ z, mem x reds → Rest d p f l x n z → PaysFor cost d p l x z y m

def Agrees (b f homes tickets : Obj A) :=
  ∀ y x j i m v, mem y homes → Link f j y x → mem b i → Le i j → HasPlace f i x →
    Tick tickets y i m v → Tick tickets x i m v

def TicketRows (op cost : Class₂ A) (n : ℕ) (b d p f l homes reds tickets r cap : Obj A) :=
  Booked op b f homes tickets r cap ∧ Covers cost n b d p f l homes reds tickets ∧
    Agrees b f homes tickets

theorem tick_low (t₀ : Shown B Γ p) (y₀ : Shown B Γ q) (i₀ : Shown B Γ l) (m₀ : Shown B Γ α) (v₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Tick (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.arithmetic s (t₀.entry (y₀.pair i₀) (m₀.pair v₀)))

theorem coord_low (b₀ : Shown B Γ p) (t₀ : Shown B Γ q) (y₀ : Shown B Γ l) (i₀ : Shown B Γ α) (v₀ : Shown B Γ β) :
    Defined B Γ (fun τ => Coord (p τ) (q τ) (l τ) (α τ) (β τ)) := by
  exact (Defined.or (Defined.and (le_def s i₀ b₀)
      (Defined.arithmetic s (v₀.eq i₀)))
    (Defined.and (Defined.arithmetic s (b₀.mem i₀))
      (by
        refine exObj s ?_
        intro X1 C1 π1 m1 v1 h1
        exact (tick_low s (t₀.comp (m1.ground B)) (y₀.comp (m1.ground B)) (i₀.comp (m1.ground B)) h1 (v₀.comp (m1.ground B))))))

theorem due_low (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (z₀ : Shown B Γ β) (y₀ : Shown B Γ γ) (i₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => Due (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (Defined.and (Defined.arithmetic s (i₀.mem d₀))
    (Defined.and (Defined.arithmetic s (z₀.mem i₀))
    (Defined.and (Defined.arithmetic s (p₀.entry i₀ x₀))
    (Defined.and (kind_def s l₀ i₀ (Expr.const _ (chipF A)))
    (Defined.or (Defined.arithmetic s (y₀.mem i₀))
      (Defined.and (trace_parent_def s p₀ y₀ i₀)
        (Defined.arithmetic s (i₀.mem y₀))))))))

theorem paysFor_low (pc : WRel cost) (d₀ : Shown B Γ p) (p₀ : Shown B Γ q) (l₀ : Shown B Γ l) (x₀ : Shown B Γ α) (z₀ : Shown B Γ β) (y₀ : Shown B Γ γ) (m₀ : Shown B Γ δ) :
    Defined B Γ (fun τ => PaysFor cost (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ)) := by
  exact (by
    refine allObj s ?_
    intro X1 C1 π1 m1 v1 h1
    refine allObj s ?_
    intro X2 C2 π2 m2 v2 h2
    exact (Defined.imp (due_low s (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (x₀.comp ((m1.trans m2).ground B)) (z₀.comp ((m1.trans m2).ground B)) (y₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)))
      (Defined.imp (fee_low s pc (d₀.comp ((m1.trans m2).ground B)) (p₀.comp ((m1.trans m2).ground B)) (l₀.comp ((m1.trans m2).ground B)) (h1.comp (m2.ground B)) h2)
      (le_def s h2 (m₀.comp ((m1.trans m2).ground B))))))

theorem ticketRows_low (po : WRel op) (pc : WRel cost) (n : ℕ) (b₀ : Shown B Γ p) (d₀ : Shown B Γ q) (p₀ : Shown B Γ l) (f₀ : Shown B Γ α) (l₀ : Shown B Γ β) (h₀ : Shown B Γ γ) (red₀ : Shown B Γ δ) (t₀ : Shown B Γ ε) (r₀ : Shown B Γ ζ) (c₀ : Shown B Γ η) :
    Defined B Γ (fun τ => TicketRows op cost n (p τ) (q τ) (l τ) (α τ) (β τ) (γ τ) (δ τ) (ε τ) (ζ τ) (η τ)) := by
  exact (Defined.and (by
      refine allObj s ?_
      intro X1 C1 π1 m1 v1 h1
      refine allObj s ?_
      intro X2 C2 π2 m2 v2 h2
      exact (Defined.imp (Defined.arithmetic s ((h1.comp (m2.ground B)).mem (h₀.comp ((m1.trans m2).ground B))))
        (Defined.imp (Defined.arithmetic s ((b₀.comp ((m1.trans m2).ground B)).mem h2))
        (Defined.imp (place_low s (f₀.comp ((m1.trans m2).ground B)) h2 (h1.comp (m2.ground B)))
        (by
          refine exObj s ?_
          intro X3 C3 π3 m3 v3 h3
          refine exObj s ?_
          intro X4 C4 π4 m4 v4 h4
          exact (Defined.and (tick_low s (t₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B)) (h1.comp ((m2.trans (m3.trans m4)).ground B)) (h2.comp ((m3.trans m4).ground B)) (h3.comp (m4.ground B)) h4)
            (Defined.and (Defined.arithmetic s ((h3.comp (m4.ground B)).mem (r₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
            (Defined.and (Defined.arithmetic s (h4.mem (c₀.comp ((m1.trans (m2.trans (m3.trans m4))).ground B))))
            (Defined.and (by
              refine exObj s ?_
              intro X5 C5 π5 m5 v5 h5
              refine exObj s ?_
              intro X6 C6 π6 m6 v6 h6
              exact (Defined.and (Register.later_def s (h5.comp (m6.ground B)) (h2.comp ((m3.trans (m4.trans (m5.trans m6))).ground B)))
                (Defined.and (coord_low s (b₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m5.trans m6))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m5.trans m6)))).ground B)) (h5.comp (m6.ground B)) h6)
                (po (h3.comp ((m4.trans (m5.trans m6)).ground B)) (h6.pair (h4.comp ((m5.trans m6).ground B)))))))
            (by
              refine allObj s ?_
              intro X7 C7 π7 m7 v7 h7
              refine allObj s ?_
              intro X8 C8 π8 m8 v8 h8
              exact (Defined.imp (tick_low s (t₀.comp ((m1.trans (m2.trans (m3.trans (m4.trans (m7.trans m8))))).ground B)) (h1.comp ((m2.trans (m3.trans (m4.trans (m7.trans m8)))).ground B)) (h2.comp ((m3.trans (m4.trans (m7.trans m8))).ground B)) (h7.comp (m8.ground B)) h8)
                (Defined.and (Defined.arithmetic s ((h7.comp (m8.ground B)).eq (h3.comp ((m4.trans (m7.trans m8)).ground B))))
                  (Defined.arithmetic s (h8.eq (h4.comp ((m7.trans m8).ground B))))))))))))))))
    (Defined.and (by
      refine allObj s ?_
      intro X9 C9 π9 m9 v9 h9
      refine allObj s ?_
      intro X10 C10 π10 m10 v10 h10
      refine allObj s ?_
      intro X11 C11 π11 m11 v11 h11
      refine allObj s ?_
      intro X12 C12 π12 m12 v12 h12
      refine allObj s ?_
      intro X13 C13 π13 m13 v13 h13
      exact (Defined.imp (Defined.arithmetic s ((h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)).mem (h₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B))))
        (Defined.imp (Defined.arithmetic s ((b₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)).mem (h10.comp ((m11.trans (m12.trans m13)).ground B))))
        (Defined.imp (place_low s (f₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)) (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)))
        (Defined.imp (tick_low s (t₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)) (h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)) (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h11.comp ((m12.trans m13).ground B)) (h12.comp (m13.ground B)))
        (Defined.imp (peak_low s (f₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B)) (h10.comp ((m11.trans (m12.trans m13)).ground B)) (h9.comp ((m10.trans (m11.trans (m12.trans m13))).ground B)) h13)
        (Defined.and (Defined.imp ((Defined.arithmetic s (h13.mem (red₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans m13)))).ground B))))).neg
            (Defined.arithmetic s ((h11.comp ((m12.trans m13).ground B)).eq (Expr.const _ (zero A)))))
          (by
            refine allObj s ?_
            intro X14 C14 π14 m14 v14 h14
            exact (Defined.imp (Defined.arithmetic s ((h13.comp (m14.ground B)).mem (red₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B))))
              (Defined.imp (rest_def s n (d₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (p₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (f₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (l₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (h13.comp (m14.ground B)) h14)
              (paysFor_low s pc (d₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (p₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (l₀.comp ((m9.trans (m10.trans (m11.trans (m12.trans (m13.trans m14))))).ground B)) (h13.comp (m14.ground B)) h14 (h9.comp ((m10.trans (m11.trans (m12.trans (m13.trans m14)))).ground B)) (h11.comp ((m12.trans (m13.trans m14)).ground B)))))))))))))
    (by
      refine allObj s ?_
      intro X15 C15 π15 m15 v15 h15
      refine allObj s ?_
      intro X16 C16 π16 m16 v16 h16
      refine allObj s ?_
      intro X17 C17 π17 m17 v17 h17
      refine allObj s ?_
      intro X18 C18 π18 m18 v18 h18
      refine allObj s ?_
      intro X19 C19 π19 m19 v19 h19
      refine allObj s ?_
      intro X20 C20 π20 m20 v20 h20
      exact (Defined.imp (Defined.arithmetic s ((h15.comp ((m16.trans (m17.trans (m18.trans (m19.trans m20)))).ground B)).mem (h₀.comp ((m15.trans (m16.trans (m17.trans (m18.trans (m19.trans m20))))).ground B))))
        (Defined.imp (link_def s (f₀.comp ((m15.trans (m16.trans (m17.trans (m18.trans (m19.trans m20))))).ground B)) (h17.comp ((m18.trans (m19.trans m20)).ground B)) (h15.comp ((m16.trans (m17.trans (m18.trans (m19.trans m20)))).ground B)) (h16.comp ((m17.trans (m18.trans (m19.trans m20))).ground B)))
        (Defined.imp (Defined.arithmetic s ((b₀.comp ((m15.trans (m16.trans (m17.trans (m18.trans (m19.trans m20))))).ground B)).mem (h18.comp ((m19.trans m20).ground B))))
        (Defined.imp (le_def s (h18.comp ((m19.trans m20).ground B)) (h17.comp ((m18.trans (m19.trans m20)).ground B)))
        (Defined.imp (place_low s (f₀.comp ((m15.trans (m16.trans (m17.trans (m18.trans (m19.trans m20))))).ground B)) (h18.comp ((m19.trans m20).ground B)) (h16.comp ((m17.trans (m18.trans (m19.trans m20))).ground B)))
        (Defined.imp (tick_low s (t₀.comp ((m15.trans (m16.trans (m17.trans (m18.trans (m19.trans m20))))).ground B)) (h15.comp ((m16.trans (m17.trans (m18.trans (m19.trans m20)))).ground B)) (h18.comp ((m19.trans m20).ground B)) (h19.comp (m20.ground B)) h20)
        (tick_low s (t₀.comp ((m15.trans (m16.trans (m17.trans (m18.trans (m19.trans m20))))).ground B)) (h16.comp ((m17.trans (m18.trans (m19.trans m20))).ground B)) (h18.comp ((m19.trans m20).ground B)) (h19.comp (m20.ground B)) h20))))))))))

#print axioms ticketRows_low

end Packets
end Forest
end Segments
end Ports
end Play
end Countable
end Inner

end OneY.WeakTR.Source
