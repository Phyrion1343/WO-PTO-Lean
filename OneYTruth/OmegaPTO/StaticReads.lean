import OneYTruth.OmegaPTO.StaticOrigin
import OneYTruth.OmegaPTO.Bands
import OmegaY.Expansion.ActualFiniteEdgeKeys

/-! Finite reflection on actual edges. Total functions on natural
indices are only used on the specified finite prefixes. -/
namespace OmegaY.PTO
open Canonical Geometry Geometry.Frame Expansion Keys

universe u
namespace Static
variable {F G : Frame} {K r n : Nat} {X : Type u} [LinearOrder X] {W : Bands K r X}
  {f g : Nat → X}

def Inc (n : Nat) (f : Nat → X) : Prop := ∀ ⦃i j⦄, i < j → j < n → f i < f j

theorem Inc.fin (h : Inc n f) : StrictMono (fun i : Fin n => f i.val) :=
  fun _ j l => h l j.isLt

def key (h : F.Ordered) (K : Nat) (e : RealStoredEdge F) (f : Nat → X) : Key K X :=
  eval (tail h K e) (fun c => f c.val)

def Holds (W : Bands K r X) (h : F.Ordered) (e : RealStoredEdge F) (f : Nat → X) (y : X) :=
  W.R (band K e) (key h K e f) (f e.parent.1.val) y

structure Reads (W : Bands K r X) (h : F.Ordered) (f : Nat → X) : Prop where
  inc : Inc F.width f
  edges : ∀ e : RealStoredEdge F, Holds W h e f (f e.lower.1.val)

theorem fits {h : F.Ordered} (e : RealStoredEdge F) (inc : Inc F.width f) :
    Fits (key h K e f) (f e.parent.1.val) := by
  refine ⟨tail_sorted h e _ inc.fin,?_⟩
  intro i y eq
  simp only [key, eval, Pi.toLex_apply] at eq
  cases l : tail h K e i with
  | none => simp [l] at eq
  | some c =>
    simp [l] at eq
    subst y
    exact inc.fin.monotone (show c ≤ e.parent.1 from (tail_bound h e l).1)

theorem from_other {h : F.Ordered} {k : G.Ordered} {e : RealStoredEdge F}
    {a : RealStoredEdge G} {μ : Nat → Nat} {y : Nat}
    (z : FromEdge h k K e a μ y) (inc : Inc F.width f) (mono : StrictMono μ)
    (hold : Holds W k a (f ∘ μ) (f y)) : Holds W h e f (f e.lower.1.val) := by
  have support : ∀ i c, tail k K a i = some c → μ c.val < F.width := by
    intro i c l
    exact (mono.monotone (tail_bound k a l).1).trans_lt
      (z.parent ▸ e.parent.1.isLt)
  let t : Template K F.width := mapSupported (tail k K a) (fun c => μ c.val) support
  have eq (j : Nat → X) : eval t (fun c => j c.val) = key k K a (j ∘ μ) :=
    eval_mapSupported_of_labels _ _ _ _ _ (fun _ _ _ => rfl)
  have eq' : eval t (fun c => c.val) = eval (tail k K a) (fun c => μ c.val) :=
    eval_mapSupported_of_labels _ _ _ _ _ (fun _ _ _ => rfl)
  have le : key h K e f ≤ key k K a (f ∘ μ) := by
    rw [← eq]
    exact eval_le_of_template_le _ _ _ inc.fin (template_le_of_nat_eval_le _ _
      (z.key.trans_eq eq'.symm))
  unfold Holds at *
  rw [← z.same,Function.comp_apply,← z.parent,← z.child] at hold
  exact W.weaken hold (fits e inc) le

theorem holds_congr {h : F.Ordered} {e : RealStoredEdge F} {y : X}
    (l : Holds W h e f y) (eq : ∀ i, i ≤ e.parent.1.val → g i = f i) :
    Holds W h e g y := by
  have same : key h K e g = key h K e f := by
    funext i
    simp only [key,eval,Pi.toLex_apply]
    cases a : tail h K e i with
    | none => rfl
    | some c => simp only [eq _ (tail_bound h e a).1]
  unfold Holds
  rw [same,eq _ le_rfl]
  exact l

theorem reads_pop {M : Mountain} {h : (Frame.ofMountain M).Ordered}
    (l : Reads W h f) (h' : (Frame.ofMountain M.pop).Ordered) : Reads W h' f := by
  let pr := PreservesColumns.pop_prefix M
  refine ⟨fun _ _ a b => l.inc a (lt_of_lt_of_le b pr.size_le),?_⟩
  intro e
  have hold := l.edges (pr.storedEdge e)
  have b : band K (pr.storedEdge e) = band K e := by
    simp only [band,PreservesColumns.storedEdge,pr.mapNode_height]
  have t : key h K (pr.storedEdge e) f = key h' K e f := by
    unfold key
    have eq : tail h K (pr.storedEdge e) = relabel (tail h' K e) pr.keyColumn := by
      funext i
      simp only [tail,pr.storedEdge_keyTemplate h' h,relabel]
      rfl
    rw [eq]
    exact eval_relabel_of_labels (tail h' K e) pr.keyColumn _ _ (fun _ => rfl)
  have p : (pr.storedEdge e).parent.1.val = e.parent.1.val := pr.mapNode_column _
  have c : (pr.storedEdge e).lower.1.val = e.lower.1.val := pr.mapNode_column _
  unfold Holds at hold
  rw [b,t,p,c] at hold
  exact hold

/-- A single compression of a finite prefix. The transport conclusions
use only the parent and its left-hand finite support. -/
theorem compress (W : Bands K r X) {i c : Nat} {q : Key K X} {β : X}
    (inc : Inc n f) (lt : ∀ a, a < n → f a < β) (hc : c < n)
    (control : W.R i q (f c) β) :
    ∃ g : Nat → X, Inc n g ∧ (∀ a, a < n → g a < f c) ∧ (∀ a, a < c → g a = f a) ∧
      (∀ (F : Frame) (h : F.Ordered) (e : RealStoredEdge F),
        e.lower.1.val < n → Holds W h e f (f e.lower.1.val) → Holds W h e g (g e.lower.1.val)) ∧
      (∀ (G : Frame) (h : G.Ordered) (e : RealStoredEdge G) (μ : Nat → Nat),
        StrictMono μ → μ e.parent.1.val < n →
        Earlier (band K e) (key h K e (f ∘ μ)) i q →
        Holds W h e (f ∘ μ) β → Holds W h e (g ∘ μ) (f c)) := by
  let a : Fin n → X := fun j => f j.val
  obtain ⟨b,mon,small,fixed,inner,outer⟩ :=
    W.reflect a ⟨c,hc⟩ inc.fin (fun j => lt _ j.isLt) control
  let g : Nat → X := fun j => if hj : j < n then b ⟨j,hj⟩ else β
  have gb (j : Nat) (hj : j < n) : g j = b ⟨j,hj⟩ := dif_pos hj
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro x y xy yn
    rw [gb _ yn,gb _ (xy.trans yn)]
    exact mon xy
  · intro x xn
    rw [gb x xn]
    exact small _
  · intro x xc
    rw [gb x (xc.trans hc)]
    exact fixed _ xc
  · intro F h e low r
    let μ : Fin F.width → Nat := fun j => j.val
    have p := (rawParent_column_lt h e.parent_eq).trans low
    have support : ∀ i c, tail h K e i = some c → μ c < n :=
      fun _ _ l => (tail_bound h e l).2.trans low
    let t := mapSupported (tail h K e) μ support
    have x : eval t a = key h K e f :=
      eval_mapSupported_of_labels _ _ _ _ _ (fun _ _ _ => rfl)
    have y : eval t b = key h K e g :=
      eval_mapSupported_of_labels _ _ _ _ _ (fun _ _ l => (gb _ (support _ _ l)).symm)
    unfold Holds at *
    rw [← y,gb _ p,gb _ low]
    apply inner
    rw [x]
    exact r
  · intro G h e μ hm pm earlier r
    have support : ∀ i c, tail h K e i = some c → μ c.val < n :=
      fun _ _ l => (hm.monotone (tail_bound h e l).1).trans_lt pm
    let t := mapSupported (tail h K e) (fun j => μ j.val) support
    have x : eval t a = key h K e (f ∘ μ) :=
      eval_mapSupported_of_labels _ _ _ _ _ (fun _ _ _ => rfl)
    have y : eval t b = key h K e (g ∘ μ) :=
      eval_mapSupported_of_labels _ _ _ _ _ (fun _ _ l => (gb _ (support _ _ l)).symm)
    unfold Holds at *
    rw [← y,Function.comp_apply,gb _ pm]
    apply outer
    · rwa [x]
    · rw [x]
      exact r

end Static
end OmegaY.PTO

#print axioms OmegaY.PTO.Static.compress
#print axioms OmegaY.PTO.Static.from_other
