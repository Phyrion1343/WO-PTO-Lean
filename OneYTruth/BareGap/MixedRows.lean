import OneYTruth.BareGap.Cap
import OneYTruth.BareGap.Search

/-! # Read the mixed price table and locate disagreements
Ordinary keys in the first d bands must be old. The remaining bands
use the formal top marker only. Disagreements are minimized before
applying either closure condition. -/
namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r : ℕ} {H : HeadData V} {A : Raw (Tests V)}

variable {W : MatrixState H r} {R : Edges H r} {δ : Axis H}

def Permitted (d : ℕ) (p : Prices H r) :=
  ((ofLex p).1.val < d ∧ (ofLex p).2 0 ≠ ⊤) ∨
    (d ≤ (ofLex p).1.val ∧ (ofLex p).2 0 = ⊤)

def RowsAt (d : ℕ) (A : Raw (Tests V)) (R : Edges H r) :=
  letI := numOrder H
  ∀ b, b ≤ a H → ∀ p x, R p x b ↔
    Permitted d p ∧ x < b ∧ PTO.Fits (ofLex p).2 x ∧
      InternalHull.Request (DiagramCode.language H A 1 r) R p x b

theorem perm_iff {x b : Axis H} {q : Key 1 (Axis H)} {j : Fin r}
    (v : ∀ i, ValidDigit H (q i)) (l : x < b) (f : PTO.Fits q x) :
    Permitted d (InternalHull.Price j q) ↔ Live d (encode b j q) := by
  change (j.val < d ∧ q 0 ≠ ⊤ ∨ d ≤ j.val ∧ q 0 = ⊤) ↔
    (j.val < d ∧ place H (q 0) < b ∨ d ≤ j.val ∧ place H (q 0) = a H)
  cases e : q 0 with
  | top => simp [place,not_lt.mpr (le_height H b)]
  | coe y => simp [place,(f.2 0 y e).trans_lt l,(v 0 y e).ne]

def edges (d : ℕ) (W : MatrixState H r) : Edges H r := fun u x b =>
  (∀ i, ValidDigit H ((ofLex u).2 i)) ∧ lookup (maskRows d W) u x b

theorem query (d : ℕ) (w : Readable H W) : Search.Query H (edges d W) := by
  intro X Γ Y Δ π m j q b c t e p _
  have h : Knows H Γ (fun _ => maskRows d W) :=
    mask_knows (w := fun _ : X => W) d (@w X Γ)
  exact (h _ m (Var.of_key j t p) e).congr fun x => (and_iff_right (t.valid x)).symm

theorem realize (p : Solution d A W) : RowsAt d A (edges d W) := by
  letI := numOrder H
  let R := edges d W
  have atom (j : Fin r) (q : Key 1 (Axis H)) (v : ∀ i, ValidDigit H (q i))
      (x y : Axis H) :
      R (InternalHull.Price j q) x y ↔ lookup (maskRows d W) (InternalHull.Price j q) x y :=
    and_iff_right v
  have h (m : Num V) (D₀ : InternalHull.Diagram 1 r m) (f : Tuple m (Axis H)) (b : Axis H) :
      Holds (DiagramCode.language H A 1 r) R D₀ f b ↔
      Holds (DiagramCode.language H A 1 r) (lookup (maskRows d W)) D₀ f b := by
    constructor
    · exact fun h => ⟨h.code,h.mono,h.low,fun _ _ _ _ e => (h.inner _ _ _ _ e).2,
        fun _ _ _ e => (h.ends _ _ _ e).2⟩
    intro h
    have v := TupleCode.below (H := H) (f := f) h.code
    exact ⟨h.code,h.mono,h.low,
      fun _ u _ _ e => ⟨DiagramCode.valid v u,h.inner _ _ _ _ e⟩,
      fun _ u _ e => ⟨DiagramCode.valid v u,h.ends _ _ _ e⟩⟩
  rintro b hb ⟨j,q⟩ x
  by_cases v : ∀ i, ValidDigit H (q i)
  · let s := encode b j q
    refine (atom j q v x b).trans ?_
    change Live d s ∧ W s x ↔ Permitted d (InternalHull.Price j q) ∧ x < b ∧ PTO.Fits q x ∧
      InternalHull.Request (DiagramCode.language H A 1 r) R (InternalHull.Price j q) x b
    have e : key s = q := key_encode _ _ v
    have eq : clause A (maskRows d W) s x ↔ x < b ∧ PTO.Fits q x ∧
        InternalHull.Request (DiagramCode.language H A 1 r) R (InternalHull.Price j q) x b := by
      unfold clause price
      rw [e]
      simp only [InternalHull.Request,Answer,h]
      rfl
    rw [← eq]
    constructor
    · rintro ⟨l,w⟩
      have c := (p s l x).mp w
      exact ⟨(perm_iff v c.1 (by rw [← e]; exact c.2.1)).mpr l,c⟩
    rintro ⟨l,c⟩
    have g : Live d s := (perm_iff v c.1 (by rw [← e]; exact c.2.1)).mp l
    exact ⟨g,(p s g x).mpr c⟩
  exact iff_of_false (fun t => v t.1)
    (fun t => v fun i z e => ((t.2.2.1.2 i z e).trans_lt t.2.1).trans_le hb)

theorem first (l : δ < a H) (w : Readable H W) : FirstDiff (edges d W) (a H) δ := by
  let R := edges d W
  let B := fun s : Addr H r => s.target = a H ∧ Difference R (a H) δ (price s)
  have a₀ (p) (e : Difference R (a H) δ p) : ∃ s : Addr H r, B s ∧ price s = p := by
    have v : ∀ i, ValidDigit H ((ofLex p).2 i) := by
      obtain ⟨x,_,bad⟩ := e
      by_contra no
      exact bad ⟨fun r => (no r.1).elim,fun r => (no r.1).elim⟩
    let t := encode (a H) (ofLex p).1 (ofLex p).2
    have eq : price t = p := by unfold t price; rw [key_encode _ _ v]; rfl
    exact ⟨t,⟨rfl,eq.symm ▸ e⟩,eq⟩
  have defn : RowRec.Small H B := by
    intro X Γ s v
    refine (Eval.axis_eq v.target (Eval.constAxis _)).and ?_
    have h : Def V Γ (fun t => ∃ x : HeadClock.O H, x.val < δ ∧
        ¬ (R (price (s t)) x.val δ ↔ R (price (s t)) x.val (a H))) := by
      refine HullTriangle.exOrd ?_
      intro Y Δ π m x u
      have y : Point H Δ (fun z => (x z).val) := Eval.axis u
      have q := (v.comp m).keyVar
      refine (Eval.axis_lt y (Eval.constAxis _)).and (Def.neg ?_)
      refine (v.comp m).split (P := fun z j =>
        R (InternalHull.Price j (key (s (π z)))) (x z).val δ ↔
          R (InternalHull.Price j (key (s (π z)))) (x z).val (a H)) ?_
      intro j
      exact (query d w π m j q y (Eval.constAxis δ) (fun z => (x z).property)).iff
        (query d w π m j q y (Eval.constAxis (a H)) (fun z => (x z).property))
    exact h.congr fun _ => ⟨fun ⟨x,h⟩ => ⟨_,h⟩,
      fun ⟨x,a,b⟩ => ⟨⟨x,a.trans l⟩,a,b⟩⟩
  rintro ⟨p,e⟩
  obtain ⟨t,h,_⟩ := a₀ p e
  obtain ⟨s,k,m⟩ := minimum defn ⟨t,h⟩
  refine ⟨price s,k.2,?_⟩
  intro q lt diff
  obtain ⟨v,a,b⟩ := a₀ q diff
  exact m v (earlier.mpr (.inr ⟨a.1.trans k.1.symm,by rwa [b]⟩)) a

#print axioms realize
#print axioms first
end OmegaY.PTO.Gap.Thin.Bare.Endpoint
