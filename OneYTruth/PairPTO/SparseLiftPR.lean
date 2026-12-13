import OneYTruth.PairPTO.SparseLift

/-!
Uniform primitive recursion of the canonical sparse embedding. All target
times, including the translated waiting times, are computed explicitly.
-/
namespace OneY.PairPTO.Sparse.Lift
open Code (Data primrec_pos uniform_stage primrec_enabled primrec_tab)
open Source.Code (primrec_schedule primrec_publicTime primrec_code)

variable {A : Type} [Primcodable A]

theorem primrec_image : Primrec₂ image :=
  Primrec₂.mk ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem primrec_clock {k p c u m : A → Nat}
    (hk : Primrec k) (hp : Primrec p) (hc : Primrec c) (hu : Primrec u) (hm : Primrec m) :
    Primrec fun z => clock (k z) (p z) (c z) (u z) (m z) :=
  primrec_code.comp hk (primrec_code.comp hp (primrec_code.comp hc (primrec_code.comp hu hm)))

theorem primrec_readImage {T : A → Data} {v : A → State} {c u x : A → Nat}
    (hT : Primrec T) (hv : Primrec v) (hc : Primrec c) (hu : Primrec u) (hx : Primrec x) :
    Primrec fun z => readImage (T z) (v z) (c z) (u z) (x z) := by
  have fx := primrec_image.comp hv hx
  have px := primrec_pos.comp hT fx
  have pc := primrec_pos.comp hT (primrec_image.comp hv hc)
  unfold readImage
  exact Primrec.ite (Primrec.nat_lt.comp hx hu)
    (Primrec.ite (Primrec.nat_lt.comp px pc) fx
      (Primrec.nat_add.comp (Primrec.fst.comp hT) (Primrec.nat_sub.comp px pc)))
    (primrec_image.comp hv (Primrec.nat_sub.comp hx (Primrec.nat_sub.comp hu hc)))

theorem primrec_reflect {t n k θ c u : A → Nat} {v : A → State}
    (ht : Primrec t) (hn : Primrec n) (hk : Primrec k) (hp : Primrec θ)
    (hc : Primrec c) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => reflect (t z) (n z) (k z) (θ z) (c z) (u z) (v z) := by
  have hm := primrec_clock hk (primrec_image.comp hv hp) (primrec_image.comp hv hc)
    (primrec_image.comp hv hu) (Primrec.fst.comp hv)
  have hB := uniform_stage.comp ht hm
  unfold reflect
  exact (Primrec.succ.comp hm).pair
    (primrec_tab (Primrec.nat_add.comp hn (Primrec.nat_sub.comp hu hc))
      (Primrec₂.mk (primrec_readImage (hB.comp Primrec.fst) (hv.comp Primrec.fst)
        (hc.comp Primrec.fst) (hu.comp Primrec.fst) Primrec.snd)))

theorem primrec_update {r t k p c u : A → Nat} {S : A → Data} {v : A → State}
    (hr : Primrec r) (ht : Primrec t) (hS : Primrec S) (hk : Primrec k)
    (hp : Primrec p) (hc : Primrec c) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => update (r z) (t z) (S z) (k z) (p z) (c z) (u z) (v z) := by
  unfold update
  exact Primrec.ite (primrec_enabled hr hS hk hp hc hu)
    (primrec_reflect ht (Primrec.fst.comp hS) hk (primrec_pos.comp hS hp)
      (primrec_pos.comp hS hc) (primrec_pos.comp hS hu) hv) hv

theorem primrec_step {r t j : A → Nat} {v : A → State}
    (hr : Primrec r) (ht : Primrec t) (hj : Primrec j) (hv : Primrec v) :
    Primrec fun z => step (r z) (t z) (j z) (v z) := by
  have sch := primrec_schedule.comp hj
  have rest := Primrec.snd.comp sch
  have tail := Primrec.snd.comp rest
  have h := primrec_update hr ht (uniform_stage.comp hr hj) (Primrec.fst.comp sch)
    (Primrec.fst.comp rest) (Primrec.fst.comp tail) (Primrec.snd.comp tail) hv
  exact h

theorem uniform_trace : Primrec₂ (fun z : Nat × Nat => trace z.1 z.2) := by
  have stepPR : Primrec₂ (fun z : Nat × Nat => fun w : Nat × State => step z.1 z.2 w.1 w.2) :=
    Primrec₂.mk (primrec_step (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.nat_rec (Primrec.const (0,[0,1])) stepPR).of_eq ?_
  rintro ⟨r,t⟩ j
  induction j with
  | zero => rfl
  | succ j ih =>
    change step r t j (Nat.rec (motive := fun _ => State) (0,[0,1]) (step r t) j) = _
    change Nat.rec (motive := fun _ => State) (0,[0,1]) (step r t) j = _ at ih
    rw [ih]
    rfl

theorem primrec_embed_comp {r t x : A → Nat} (hr : Primrec r) (ht : Primrec t) (hx : Primrec x) :
    Primrec (fun z => embed (r z) (t z) (x z)) := by
  have j := primrec_publicTime.comp hx
  exact primrec_image.comp (uniform_trace.comp (hr.pair ht) j)
    (primrec_pos.comp (uniform_stage.comp hr j) hx)

theorem uniform_embed :
    Primrec (fun z : Nat × Nat × Nat => embed z.1 z.2.1 z.2.2) :=
  primrec_embed_comp Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

theorem primrec_embed (r t : Nat) : Primrec (embed r t) :=
  primrec_embed_comp (Primrec.const r) (Primrec.const t) Primrec.id

/-- The same map transfers any descending sequence for the smaller fragment. -/
theorem descent {r t : Nat} (hr : 0 < r) (le : r ≤ t) (g : Nat → Nat)
    (h : ∀ n, Code.lt r (g (n+1)) (g n)) :
    ∀ n, Code.lt t (embed r t (g (n+1))) (embed r t (g n)) :=
  fun n => embed_lt hr le (h n)

end OneY.PairPTO.Sparse.Lift

#print axioms OneY.PairPTO.Sparse.Lift.uniform_embed
#print axioms OneY.PairPTO.Sparse.Lift.descent
