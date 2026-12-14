import OneYTruth.Gap.Saturation
import OneYTruth.Gap.NameTransport

/-!
# The two cuts in the countable bounding argument (§5.2)

The first cut enters the original callback. The second cut copies a witness
and its evidence below the first point of the bound. The copied evidence is
available to the *original* callback, despite possible changes to its key.
A single type table holds both heaps. This is the geometric and typed-name
part of the transition, not a translation of the full axiom scheme.
-/
namespace OmegaY.PTO.Gap
open OmegaY.Keys

universe u
variable {K L r n : Nat} {X : Type u} [LinearOrder X]
  {W : Bands K r X} {i j : Nat} {q : Key K X} {c : Fin n} {b : X}
  {f g : Fin n → X}

structure Reflected (W : Bands K r X) (f g : Fin n → X) (c : Fin n)
    (i : Nat) (q : Key K X) (b : X) : Prop where
  mono : StrictMono g
  below : ∀ z, g z < f c
  fix : ∀ z, z < c → g z = f z
  inner : ∀ j (v : Template K n) a z, W.R j (eval v f) (f a) (f z) →
    W.R j (eval v g) (g a) (g z)
  returned : ∀ j (v : Template K n) a, Earlier j (eval v f) i q →
    W.R j (eval v f) (f a) b → W.R j (eval v g) (g a) (f c)

theorem reflect (sf : StrictMono f) (bd : ∀ z, f z < b) (h : W.R i q (f c) b) :
    ∃ g, Reflected W f g c i q b := by
  obtain ⟨g,sg,gb,fix,inn,en⟩ := W.reflect f c sf bd h
  exact ⟨g,sg,gb,fix,inn,en⟩

theorem Reflected.nonincrease (h : Reflected W f g c i q b)
    (sf : StrictMono f) (x : Fin n) : g x ≤ f x := by
  rcases lt_or_ge x c with l | l
  · exact (h.fix _ l).le
  · exact (h.below _).le.trans (sf.monotone l)

/-- The actual key after reflection may be lower than the old one. -/
theorem Reflected.reconnect (copy : Reflected W f g c i q b)
    (s : Strong W) (sf : StrictMono f) (h : W.R i q (f c) b)
    {v : Template K n} {x : Fin n} (price : Earlier j (eval v f) i q)
    (edge : W.R j (eval v f) (f x) b) :
    Earlier j (eval v g) i q ∧ W.R j (eval v g) (g x) b := by
  have low := earlier_move (copy.nonincrease sf) v price
  have new := copy.returned j v x price edge
  have ok := W.valid new
  exact ⟨low, s.2 new (s.1 h low (fit_later ok.2.1 ok.2.2.le))⟩

abbrev Fields (K L n : Nat) := Fin n → NameTy K (Fin n) (OBlock L (Fin n))

/-- The concrete result of the second cut. The guard B, the receiver b,
and all old type entries remain in place. The witness may itself equal B. -/
theorem return_witness (s : Strong W) (sf : StrictMono f) (bd : ∀ z, f z < b)
    (guard : W.R i q (f c) b)
    (T : Fields K L n) (prior : ∀ m, (T m).Prior m)
    (P : PublicTy K L n) (frozen : P.Frozen c)
    (a : OBlock L (Fin n)) (x : Fin n) (typed : T x = P.openWitness a)
    (v : Template K n) (low : Earlier j (eval v f) i q)
    (edge : W.R j (eval v f) (f x) b) :
    ∃ (g : Fin n → X) (table : X → Option (NameTy K X (OBlock L X))),
      Reflected W f g c i q b ∧
      (∀ z, g (a z) < f c) ∧
      (∀ m, table (f m) = some ((T m).atNames f)) ∧
      (∀ m, table (g m) = some ((T m).atNames g)) ∧
      table (g x) = some (P.interpret f (g ∘ a)) ∧
      Earlier j (eval v g) i q ∧ W.R j (eval v g) (g x) b := by
  obtain ⟨g,h⟩ := reflect sf bd guard
  obtain ⟨table,old,new,_⟩ := NameTy.glue T prior sf h.mono h.fix h.below
  refine ⟨g,table,h,fun z => h.below (a z),old,new,?_,h.reconnect s sf guard low edge⟩
  rw [new,typed,NameTy.public_rebind P a f g c h.fix frozen]

/-- Both cuts, including a possibly late first argument.
The first callback is at f k, and f c is its captured guard. We keep the
second diagram the same size: old f k is the receiver, while g k is an
ordinary fresh copy of that record. -/
theorem two_cuts (s : Strong W) (sf : StrictMono f) (bd : ∀ z, f z < b)
    {k : Fin n} {h : Nat} {u : Key K X}
    (invoke : W.R h u (f k) b) (guard : W.R i q (f c) (f k))
    (T : Fields K L n) (prior : ∀ m, (T m).Prior m)
    (P : PublicTy K L n) (frozen : P.Frozen c)
    (a : OBlock L (Fin n)) (ak : ∀ z, a z < k)
    (x : Fin n) (typed : T x = P.openWitness a)
    (v : Template K n) (first : Earlier j (eval v f) h u) (low : Earlier j (eval v f) i q)
    (edge : W.R j (eval v f) (f x) b) :
    ∃ (g l : Fin n → X) (table : X → Option (NameTy K X (OBlock L X))),
      Reflected W f g k h u b ∧
      Reflected W g l c i q (f k) ∧
      (∀ d, g (a d) = f (a d)) ∧ (∀ d, l (a d) < f c) ∧
      (∀ m, m < k → table (f m) = some ((T m).atNames f)) ∧
      (∀ m, table (l m) = some ((T m).atNames l)) ∧
      table (l x) = some (P.interpret f (l ∘ a)) ∧
      Earlier j (eval v l) i q ∧ W.R j (eval v l) (l x) (f k) ∧ f k < b := by
  obtain ⟨g,A⟩ := reflect sf bd invoke
  have ck := sf.lt_iff_lt.mp (W.valid guard).2.2
  have gc := A.fix c ck
  have guard' : W.R i q (g c) (f k) := gc.symm ▸ guard
  obtain ⟨l,table,B,prec,old,new,ty,le,back⟩ :=
    return_witness s A.mono A.below guard' T prior P frozen a x typed v
      (earlier_move (A.nonincrease sf) v low) (A.returned _ _ _ first edge)
  refine ⟨g,l,table,A,B,fun d => A.fix _ (ak d),
    fun d => (prec d).trans_eq gc,?_,new,?_,le,back,bd k⟩
  · intro m mk
    rw [← A.fix m mk,old,NameTy.prior_agree (T m) (prior m) mk A.fix]
  · rw [new,typed]
    exact congrArg some (P.public_rebind a f l c
      (fun m mc => (B.fix m mc).trans (A.fix m (mc.trans ck))) frozen)

end OmegaY.PTO.Gap
#print axioms OmegaY.PTO.Gap.return_witness
#print axioms OmegaY.PTO.Gap.two_cuts
