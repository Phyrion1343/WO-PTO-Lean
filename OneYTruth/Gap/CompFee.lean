import OneYTruth.Gap.CompBound

/-! Dynamic payment on a single ordinal block. The recursive branch
may reset its slot counter on a strictly earlier block. A new slot
price is always computed in the actual target diagram. -/
namespace OmegaY.PTO.Gap.Comp.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {a b x : X} {f g : X → X}
  {p : Prices.Price K X}

def fee (T : Setup K r m D X) (w : T.State) (x : X) (n : ℕ) :=
  T.dyn w (r+2) (fun _ => x) n

theorem present_ord (o : a ∈ w.ord) : Present w w.b (fun _ : Fin (K+1) => a) :=
  fun _ => ⟨o,w.below _ (World.ordinal o).mem⟩

theorem fee_supported (o : a ∈ w.ord) (n : ℕ) : T.inWorld w (T.fee w a n) :=
  (dyn_fits (T:=T) (present_ord o) (fun _ _ _ => le_rfl) w.boundary _ _).2

theorem fee_moved (e : World.Embed T.W w w.b u f)
    (o : a ∈ w.ord) (l : T.fee w a n < p) : T.fee u (f a) n < p := by
  change T.dyn u _ (f ∘ fun _ => a) _ < _
  rw [dyn_map e _ _ (present_ord o)]
  apply Prices.earlier.mpr
  have eq := Prices.earlier.mp l
  obtain ⟨v,he⟩ := Allocation.Supported.template (fee_supported o n)
  change Earlier _ (move f (ofLex (T.fee w a n)).2) _ _
  rw [← he,move_eval]
  rw [← he] at eq
  exact earlier_move (f:=fun i => (w.points.orderIsoOfFin rfl i).val)
    (fun i => e.le _ (by rw [World.below_iff]; exact (w.points.orderIsoOfFin rfl i).2)) v eq

theorem fee_less (o : a ∈ w.ord) (l : n+1 ≤ Prices.width D) :
    T.fee w a n < T.fee w a (n+1) :=
  T.dyn_lt w _ _ (present_ord o) (Nat.lt_succ_self _) l

theorem fee_fit (o : a ∈ w.ord) (h : w.Site x) (l : a < x) (n : ℕ) :
    FitsAt (T.fee w a n) x :=
  (dyn_fits (T:=T) (k:=fun _ => a) (fun _ => ⟨o,l⟩)
    (fun _ _ _ => le_rfl) h.toCut _ _).1

theorem fee_bound (o : a ∈ w.ord) (l : n+1 ≤ Prices.width D)
    (h : T.Edge (T.fee w a (n+1)) x w.b) : a < x := by
  have ub : w.slot a (Prices.Grid.index D (n+1)) ≤ x := by
    apply h.fit.2 (Fin.last K)
    simp [fee,dyn]
  have lt : (0 : Fin (Prices.width D+1)) < Prices.Grid.index D (n+1) := by
    change 0 < min (n+1) (Prices.width D)
    omega
  exact (w.first _ o).symm.trans_lt (((w.inside _ o) lt).trans_le ub)

theorem fee_earlier (o : a ∈ w.ord) (s : b ∈ w.ord) (l : b < a) (n k : ℕ) :
    T.fee w b n < T.fee w a k := by
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,0,
    fun i h => (Fin.not_lt_zero i h).elim,WithTop.coe_lt_coe.mpr ?_⟩)
  apply lt_of_lt_of_le (w.across _ s _ o l _)
  exact (w.first _ o).symm.trans_le ((w.inside _ o).monotone (Fin.zero_le _))

theorem spawn_fee (pay : T.Pay w p) (o : a ∈ w.ord) (l : T.fee w a n < p) (i : ℕ) :
    ∃ u f x, T.Spawn w u f p (T.fee u (f a) n) x ∧ T.anchor i ∈ u.points := by
  obtain ⟨_,f,u,x,q,inc,_⟩ := T.spawn pay {T.anchor i}
    (fun _ h => (Finset.mem_singleton.mp h).trans_le (T.A.below _).le)
    (fun _ f => relabel f (T.fee w a n)) (by
      intro u f e _
      change relabel f (T.dyn w (r+2) (fun _ => a) n) < _ ∧
        FitsAt (relabel f (T.dyn w (r+2) (fun _ => a) n)) _ ∧
        T.inWorld u (relabel f (T.dyn w (r+2) (fun _ => a) n))
      rw [← dyn_map e.toEmbed _ _ (present_ord o)]
      exact ⟨fee_moved e.toEmbed o l,dyn_fits
        (present_ord (e.ord _ o (w.below _ (World.ordinal o).mem)))
        (fun _ _ _ => le_rfl) u.boundary _ _⟩)
  have eq : T.fee u (f a) n = relabel f (T.fee w a n) :=
    dyn_map q.toEmbed _ _ (present_ord o)
  exact ⟨u,f,x,eq.symm ▸ q,inc (Finset.mem_singleton_self _)⟩

theorem Spawn.feeBody (s : T.Spawn w u f p (T.fee u (f a) n) x)
    (o : a ∈ w.ord) (e : World.Future T.W u x z g) :
    T.Flow w z (g ∘ f) p ∧ T.Pay z (T.fee z (g (f a)) n) := by
  have l : Present u x (fun _ : Fin (K+1) => f a) := fun _ =>
    ⟨s.ord _ o (w.below _ (World.ordinal o).mem),s.after _ (World.ordinal o).mem⟩
  have eq : T.fee z (g (f a)) n = relabel g (T.fee u (f a) n) :=
    dyn_map e.toEmbed _ _ l
  rw [eq]
  exact s.stored _ _ e

end OmegaY.PTO.Gap.Comp.Setup
