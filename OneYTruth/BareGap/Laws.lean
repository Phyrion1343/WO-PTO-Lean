import OneYTruth.BareGap.MixedRows

/-! A lower endpoint price stays lower after one reply. The only
nonconstant key in the same band is frozen below the sender. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}


variable {p q : Prices H r} {R : Edges H r} {x y z : Axis H}

theorem price_stable {N : Type} [LinearOrder N] {n : N}
    {f g : Tuple n (Axis H)} {j : Fin r} {t : Form 1 n}
    (pin : Freeze x f g) (fit : PTO.Fits (ofLex p).2 x)
    (lt : InternalHull.Price j (value t f) < p) :
    InternalHull.Price j (value t g) < p := by
  rcases p with ⟨u,k⟩
  rcases Prod.Lex.lt_iff.mp lt with l|⟨e,l⟩
  · exact Prod.Lex.lt_iff.mpr (.inl l)
  change j = u at e
  subst u
  refine Prod.Lex.lt_iff.mpr (.inr ⟨rfl,key_lt.mpr ?_⟩)
  have l₀ : value t f 0 < k 0 := key_lt.mp l
  change (match t 0 with | none => ⊤ | some i => ↑(f i)) < k 0 at l₀
  change (match t 0 with | none => ⊤ | some i => ↑(g i)) < k 0
  cases e : t 0 with
  | none => rw [e] at l₀; exact l₀
  | some i =>
    rw [e] at l₀
    change (f i : WithTop (Axis H)) < k 0 at l₀
    change (g i : WithTop (Axis H)) < k 0
    cases c : k 0 with
    | top => exact WithTop.coe_lt_top _
    | coe v =>
      rw [c] at l₀
      have low : f i < x := (WithTop.coe_lt_coe.mp l₀).trans_le (fit.2 0 v c)
      rw [pin i low]
      exact l₀

namespace RowsAt

theorem shape (rows : RowsAt d A R) (e : R p x y) :
    Permitted d p ∧ x < y ∧ PTO.Fits (ofLex p).2 x := by
  letI := numOrder H
  obtain ⟨u,l,f,_⟩ := (rows y (le_height H _) _ _).mp e
  exact ⟨u,l,f⟩

theorem weaken (rows : RowsAt d A R) (e : R q x y) (l : p ≤ q)
    (ok : Permitted d p) (fit : PTO.Fits (ofLex p).2 x) : R p x y := by
  letI := numOrder H
  obtain ⟨_,a,_,h⟩ := (rows y (le_height H _) _ _).mp e
  refine (rows _ (le_height H _) _ _).mpr ⟨ok,a,fit,?_⟩
  exact fun m D k f g b => h m D k f g (fun _ _ _ s => (b _ _ _ s).trans_le l)

theorem trans (rows : RowsAt d A R) (a : R p x y) (b : R p y z) : R p x z := by
  letI := numOrder H
  obtain ⟨ok,l,f,h⟩ := (rows y (le_height H _) _ _).mp a
  obtain ⟨_,m,u,t⟩ := (rows z (le_height H _) _ _).mp b
  refine (rows _ (le_height H _) _ _).mpr ⟨ok,l.trans m,f,?_⟩
  intro n D k v good sub
  obtain ⟨w,a₀,pin⟩ := t _ D k _ good sub
  have low : InternalHull.Below D w p :=
    fun j t i d => price_stable pin u (sub j t i d)
  obtain ⟨g,b₀,q⟩ := h _ D k _ a₀ low
  refine ⟨g,b₀,?_⟩
  intro i e
  have a := pin i (e.trans l)
  exact (q i (a.trans_lt e)).trans a

end RowsAt

#print axioms RowsAt.trans

end OmegaY.PTO.Gap.Thin.Bare.Endpoint
