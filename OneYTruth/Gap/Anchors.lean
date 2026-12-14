import OneYTruth.Gap.Bounding
import Mathlib.Data.Sum.Order

/-!
# Static prices and a separator (§2)

A single band with positive key arity already provides the required
anchors. Any finite set of used anchors can be frozen in one reflection.
The separator keeps machine points above even the unused anchors.
-/
namespace OmegaY.PTO.Gap.Anchors
open OmegaY.Keys

universe u
variable {K r m n : ℕ} {X : Type u} [LinearOrder X]
  {W : Bands (K+1) r X} {i : ℕ} {q : Key (K+1) X} {x y b : X}

abbrev Level (m : ℕ) := Lex (ℕ ⊕ Fin m)

def constant (K : ℕ) (x : X) : Key (K+1) X :=
  toLex fun _ => ↑x

theorem constant_strict (K : ℕ) : StrictMono (constant (X:=X) K) := by
  intro a z l
  exact ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim, WithTop.coe_lt_coe.mpr l⟩

theorem constant_low (K : ℕ) (x : X) : constant K x < high (K+1) X :=
  ⟨0,fun j hj => (Fin.not_lt_zero j hj).elim, WithTop.coe_lt_top x⟩

theorem constant_fits (K : ℕ) (h : x ≤ y) : Fits (constant K x) y := by
  refine ⟨fun _ _ _ => le_rfl, ?_⟩
  intro _ z e
  exact (WithTop.coe_injective e).symm.trans_le h

/-- A reflection of a singleton creates a point strictly below the cut. -/
theorem below (ctrl : W.R i q x b) : ∃ z, z < x := by
  obtain ⟨g,_,small,_⟩ := W.reflect (fun _ : Fin 1 => x) 0
    (fun a b l => (l.ne (Subsingleton.elim a b)).elim) (fun _ => (W.valid ctrl).2.2) ctrl
  exact ⟨g 0,small 0⟩

theorem between (ctrl : W.R i q x b) (yx : y < x) : ∃ z, y < z ∧ z < x := by
  let f : Fin 2 → X := fun j => if j = 0 then y else x
  have h₀ : f 0 = y := rfl
  have h₁ : f 1 = x := rfl
  have mono : StrictMono f := by
    intro a z l
    have le : a = 0 := by omega
    have re : z = 1 := by omega
    rw [le,re,h₀,h₁]
    exact yx
  have bd (z : Fin 2) : f z < b :=
    (mono.monotone (show z ≤ 1 by omega)).trans_lt (W.valid ctrl).2.2
  obtain ⟨g,s,low,fix,_⟩ := W.reflect f 1 mono bd ctrl
  have e : g 0 = y := fix _ (by decide)
  exact ⟨g 1,e.symm.trans_lt (s (by decide : (0 : Fin 2) < 1)),low 1⟩

theorem unbounded_under (ctrl : W.R i q x b) : NoMaxOrder (Set.Iio x) := by
  refine ⟨fun y => ?_⟩
  obtain ⟨z,l,h⟩ := between ctrl y.property
  exact ⟨⟨z,h⟩,l⟩

/-- A genuine edge below the initial point. It is obtained in the same
band by lowering the all-top key to the constant key at the cut. -/
theorem under_start (W : Bands (K+1) (r+1) X) :
    ∃ u, W.R r (constant K u) u W.p := by
  have l := Nat.lt_succ_self r
  have init := W.initial r l
  have lower := W.start l (constant_fits K (le_refl W.p))
  obtain ⟨g,_,_,_,_,ends⟩ := W.reflect (fun _ : Fin 1 => W.p) 0
    (fun a b h => (h.ne (Subsingleton.elim a b)).elim) (fun _ => W.lt) init
  exact ⟨g 0,ends r (fun _ => some 0) 0 (.inr ⟨rfl,constant_low K W.p⟩) lower⟩

structure Frame (X : Type u) [LinearOrder X] (p : X) (m : ℕ) where
  anchor : Level m → X
  sep : X
  mono : StrictMono anchor
  below : ∀ a, anchor a < sep
  small : sep < p

theorem frame (W : Bands (K+1) (r+1) X) (m : ℕ) : Nonempty (Frame X W.p m) := by
  obtain ⟨u,edge⟩ := under_start W
  obtain ⟨z,l⟩ := below edge
  letI : Nonempty (Set.Iio u) := ⟨⟨z,l⟩⟩
  letI := unbounded_under edge
  obtain ⟨a,sa⟩ := Nat.exists_strictMono (Set.Iio u)
  letI := unbounded_under (W.initial r (Nat.lt_succ_self _))
  let start : Set.Iio W.p := ⟨u,(W.valid edge).2.2⟩
  obtain ⟨v,sv,zero⟩ := Nat.exists_strictMono' start
  have left (n j : ℕ) : (a n).val < (v j).val := by
    have le := sv.monotone (Nat.zero_le j)
    rw [zero] at le
    exact lt_of_lt_of_le (show (a n).val < u from (a n).property) le
  let addr (x : Level m) : X :=
    Sum.elim (fun i => (a i).val) (fun j : Fin m => (v j.val).val) (ofLex x)
  refine ⟨addr,(v m).val,?_,?_,(v m).property⟩
  · intro i j h
    change Sum.Lex (· < ·) (· < ·) (ofLex i) (ofLex j) at h
    change Sum.elim _ _ (ofLex i) < Sum.elim _ _ (ofLex j)
    cases h with
    | inl e => exact sa e
    | inr e => exact sv e
    | sep n j => exact left n j.val
  · intro i
    unfold addr
    cases ofLex i with
    | inl n => exact left _ _
    | inr j => exact sv j.isLt

namespace Frame
variable {p : X} (A : Frame X p m)

/-- Repeating a single anchor realizes a price of any positive arity. -/
def key (K : ℕ) (z : Level m) : Key (K+1) X := constant K (A.anchor z)

theorem strict (K : ℕ) : StrictMono (A.key K) :=
  (constant_strict K).comp A.mono

theorem earlier (K i : ℕ) {z w : Level m} (l : z < w) :
    Earlier i (A.key K z) i (A.key K w) := .inr ⟨rfl,A.strict K l⟩

theorem fits (K : ℕ) (z : Level m) (l : A.sep < x) : Fits (A.key K z) x :=
  constant_fits K ((A.below z).trans l).le

theorem coordinates (K : ℕ) (z : Level m) (l : A.sep < x)
    (i : Fin (K+1)) (y : X) (eq : A.key K z i = ↑y) : y < x :=
  (WithTop.coe_injective eq).symm.trans_lt ((A.below z).trans l)

theorem initial (D : Frame X W.p m) (l : i < r) (z : Level m) :
    W.R i (D.key K z) W.p W.E :=
  W.start l (D.fits _ _ D.small)

variable {f g : Fin n → X} {c : Fin n}

/-- A transition can use only finitely many static keys. The same copy
preserves internal and endpoint references at all those keys. The separator
also protects the entire infinite family of unused prices. -/
structure StaticCopy (A : Frame X p m) (S : Finset (Level m)) (W : Bands (K+1) r X)
    (f g : Fin n → X) (c : Fin n) (i : ℕ) (q : Key (K+1) X) (b : X) : Prop where
  diagram : Reflected W f g c i q b
  separated : ∀ a, A.sep < f a → A.sep < g a
  inner : ∀ z ∈ S, ∀ j a d, W.R j (A.key K z) (f a) (f d) →
    W.R j (A.key K z) (g a) (g d)
  returned : ∀ z ∈ S, ∀ j a, Earlier j (A.key K z) i q →
    W.R j (A.key K z) (f a) b → W.R j (A.key K z) (g a) (f c)

/-- A key may become active only after reflection. -/
theorem available {A : Frame X p m} {S : Finset (Level m)}
    (h : StaticCopy A S W f g c i q b) {a : Fin n} (l : A.sep < f a)
    (z : Level m) : Fits (A.key K z) (g a) :=
  A.fits _ z (h.separated a l)

theorem static_reflect (S : Finset (Level m)) (sf : StrictMono f)
    (bd : ∀ a, f a < b) (above : A.sep < f c) (ctrl : W.R i q (f c) b) :
    ∃ g, StaticCopy A S W f g c i q b := by
  let d := insert A.sep (Finset.univ.image f ∪ S.image A.anchor)
  have old (a) : f a ∈ d := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  have price (z) (hz : z ∈ S) : A.anchor z ∈ d := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  have mid : A.sep ∈ d := Finset.mem_insert_self _ _
  have bounded (y) (hy : y ∈ d) : y < b := by
    rcases Finset.mem_insert.mp hy with rfl|h
    · exact above.trans (bd c)
    rcases Finset.mem_union.mp h with a|a
    · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp a
      exact bd t
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp a
    exact (A.below z).trans (above.trans (bd c))
  let e := d.orderIsoOfFin rfl
  let F := fun j => (e j).val
  let push (a) := e.symm ⟨f a,old a⟩
  have fs : StrictMono F := fun _ _ l => e.strictMono l
  have inv (a) : F (push a) = f a := by simp [F,push]
  have inc : StrictMono push := by
    intro a z l
    apply fs.lt_iff_lt.mp
    rw [inv,inv]
    exact sf l
  have paid : W.R i q (F (push c)) b := by rw [inv]; exact ctrl
  obtain ⟨G,h⟩ := reflect fs (fun a => bounded _ (e a).2) paid
  have small := h.below
  have ends := h.returned
  rw [inv] at small ends
  let g := G ∘ push
  have keyEq (v : Template (K+1) n) : eval (relabel v push) F = eval v f :=
    eval_relabel_of_labels v push f F inv
  have moved : Reflected W f g c i q b := by
    refine ⟨h.mono.comp inc, fun a => small _,fun a l => (h.fix _ (inc l)).trans (inv a),?_,?_⟩
    · intro j v a z edge
      have lift := h.inner j (relabel v push) (push a) (push z)
      rw [keyEq,inv,inv,eval_relabel] at lift
      exact lift edge
    · intro j v a lt edge
      have lift := ends j (relabel v push) (push a)
      rw [keyEq,inv,eval_relabel] at lift
      exact lift lt edge
  have stay (y : X) (hy : y ∈ d) (lo : y < f c) : G (e.symm ⟨y,hy⟩) = y := by
    have oldY : F (e.symm ⟨y,hy⟩) = y := by simp [F]
    exact (h.fix _ (fs.lt_iff_lt.mp (by rw [oldY,inv]; exact lo))).trans oldY
  have named (z) (hz : z ∈ S) : ∃ v : Template (K+1) d.card,
      eval v F = A.key K z ∧ eval v G = A.key K z := by
    let idx := e.symm ⟨A.anchor z,price z hz⟩
    have a : F idx = A.anchor z := by simp [F,idx]
    have u : G idx = A.anchor z := stay _ _ ((A.below z).trans above)
    exact ⟨fun _ => some idx,congrArg (constant K) a,congrArg (constant K) u⟩
  refine ⟨g,moved,?_,?_,?_⟩
  · intro a l
    apply (stay _ mid above).symm.trans_lt
    apply h.mono
    apply fs.lt_iff_lt.mp
    rw [inv]
    simpa [F] using l
  · intro z hz j a w edge
    obtain ⟨v,oldKey,newKey⟩ := named z hz
    have lift := h.inner j v (push a) (push w)
    rw [oldKey,newKey,inv,inv] at lift
    exact lift edge
  · intro z hz j a lt edge
    obtain ⟨v,oldKey,newKey⟩ := named z hz
    have lift := ends j v (push a)
    rw [oldKey,newKey,inv] at lift
    exact lift lt edge

end Frame
end OmegaY.PTO.Gap.Anchors
#print axioms OmegaY.PTO.Gap.Anchors.frame
#print axioms OmegaY.PTO.Gap.Anchors.Frame.strict
#print axioms OmegaY.PTO.Gap.Anchors.Frame.initial
#print axioms OmegaY.PTO.Gap.Anchors.Frame.static_reflect
