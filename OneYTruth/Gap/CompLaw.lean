import OneYTruth.Gap.CompDispatch
import OneYTruth.Gap.CompNumeric

/-! A law can observe comparisons, but only new blocks furnish new
ordinal names. This is the portfolio of operations used by the law
scripts, with concrete name transport. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function
variable {K r m D : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {f : X → X} {v : Store K r m X}

abbrev Route (T : Setup K r m D X) (w u : T.State) (f : X → X) :=
  T.Flow w u f (T.ordBudget 0)

theorem routePush (a : T.Route w u f) : T.data.Push w u (ren K r m f) :=
  a.push (show r+2 ≤ r+4 by omega)

theorem routeVal (a : T.Route w u f) {d p} (ok : Ready w w.b v)
    (h : T.data.has w d v p) : T.data.has u d (Store.map f v) p :=
  (routePush a).has ok h

theorem routeOrder (a : T.Route w u f) (ok : Ready w w.b v) (i j) :
    ((Store.map f v).ord i < (Store.map f v).ord j ↔ v.ord i < v.ord j) ∧
    ((Store.map f v).ord i = (Store.map f v).ord j ↔ v.ord i = v.ord j) :=
  ⟨(a.cmp _ _ (ok .ord i) (ok .ord j)).1,(a.cmp _ _ (ok .ord i) (ok .ord j)).2.1⟩

structure LawOps (T : Setup K r m D X) : Prop where
  alloc : ∀ {w v n} (d) (p : F K r m), Callable d p → T.data.pay (n+1) w → T.data.ok w v →
    (∀ u f, T.Route w u f → T.data.pay n u →
      T.data.demand u d (Store.map f v) p → T.Win u) →
    (∀ u f, T.Route w u f → T.data.pay n u →
      T.data.has u d (Store.map f v) p → T.Win u) →
    T.Win w
  later : ∀ {w n}, T.data.pay (n+1) w →
    (∀ u f, T.Route w u f → T.data.pay n u → ∀ z, z ∈ u.ord →
      (∀ a ∈ w.ord, f a < z) → T.Win u) → T.Win w

end OmegaY.PTO.Gap.Comp.Setup
