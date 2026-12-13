import OneYTruth.OmegaPTO.FairOrder

/-! The limit order is read by immutable birth names. For every finite
set of names, coordinates in a sufficiently late stage give an exact
order embedding. In particular this applies to arbitrary control keys. -/
namespace OmegaY.PTO.Fair
open Keys
noncomputable section

structure Naming (K r : Nat) (X : Type) [LinearOrder X] where
  name : X ≃ Nat
  ord : ∀ x y, x < y ↔ Lt K r (name x) (name y)

namespace Naming
variable {X : Type} [LinearOrder X] {K r n m l i : Nat} {q v : Key K X} {x y : X}
  (d : Naming K r X)

def Seen (m : Nat) (x : X) := d.name x < (atTime K r m).n
def position (m : Nat) (x : X) := (atTime K r m).pos (d.name x)
def Support (m : Nat) (q : Key K X) := ∀ i (z : X), q i = ↑z → d.Seen m z
def Holds (m i : Nat) (q : Key K X) (x y : X) :=
  (atTime K r m).Held i (mapKey d.name q) (d.name x) (d.name y)
def R (i : Nat) (q : Key K X) (x y : X) := ∃ m, d.Holds m i q x y

theorem eventually {A : Type} [Finite A] (P : Nat → A → Prop)
    (h : ∀ a, ∃ n, ∀ m, n ≤ m → P m a) : ∃ n, ∀ m, n ≤ m → ∀ a, P m a := by
  classical
  letI := Fintype.ofFinite A
  choose k hk using h
  exact ⟨Finset.univ.sup k,fun m l a => hk a m
    ((Finset.le_sup (f:=k) (Finset.mem_univ a)).trans l)⟩

theorem seen_mono (a : d.Seen m x) (b : m ≤ l) : d.Seen l x :=
  Nat.lt_of_lt_of_le a ((width (K:=K) (r:=r)).monotone b)

theorem support_time (q : Key K X) : ∃ n, ∀ m, n ≤ m → d.Support m q := by
  apply eventually (fun m i => ∀ z : X, q i = ↑z → d.Seen m z)
  intro i
  cases e : q i with
  | top => exact ⟨0,by intros; simp_all⟩
  | coe x =>
    refine ⟨d.name x,fun m l z eq => ?_⟩
    have := WithTop.coe_eq_coe.mp eq
    subst z
    exact by_time l

theorem comparison (a : d.Seen m x) (b : d.Seen m y) :
    d.position m x < d.position m y ↔ x < y := ((d.ord x y).trans (at_iff a b)).symm

theorem weak (a : d.Seen m x) (b : d.Seen m y) :
    d.position m x ≤ d.position m y ↔ x ≤ y :=
  by rw [← not_lt,← not_lt, d.comparison b a]

theorem slot_lt (a : d.Support m q) (b : d.Support m v) (i j : Fin K) :
    mapKey (d.position m) q i < mapKey (d.position m) v j ↔ q i < v j := by
  cases e : q i with
  | top => simp [mapKey,e]
  | coe z =>
    cases g : v j with
    | top => simp [mapKey,e,g]
    | coe w => simp [mapKey,e,g,d.comparison (a i z e) (b j w g)]

theorem key_lt (a : d.Support m q) (b : d.Support m v) (h : q < v) :
    mapKey (d.position m) q < mapKey (d.position m) v := by
  obtain ⟨i,p,l⟩ := h
  exact ⟨i,fun j e => congrArg (WithTop.map (d.position m)) (p j e),
    (d.slot_lt a b i i).mpr l⟩

theorem fits (a : d.Support m q) (b : d.Seen m x) :
    Fits (mapKey (d.position m) q) (d.position m x) ↔ Fits q x := by
  constructor
  · rintro ⟨h,f⟩
    refine ⟨fun i j l => le_of_not_gt (fun t => ((d.slot_lt a a j i).mpr t).not_ge (h l)),?_⟩
    intro i y e
    apply (d.weak (a i y e) b).mp
    exact f i _ (by simp [mapKey,e])
  · rintro ⟨h,f⟩
    refine ⟨fun i j l => le_of_not_gt (fun t => ((d.slot_lt a a j i).mp t).not_ge (h l)),?_⟩
    intro i y e
    cases p : q i with
    | top => simp [mapKey,p] at e
    | coe z =>
      simp [mapKey,p] at e
      exact e ▸ (d.weak (a i z p) b).mpr (f i z p)

theorem holds_iff : d.Holds m i q x y ↔ d.Seen m x ∧ d.Seen m y ∧ d.Support m q ∧
    (atTime K r m).A i (mapKey (d.position m) q) (d.position m x) (d.position m y) := by
  have eq : mapKey (atTime K r m).pos (mapKey d.name q) = mapKey (d.position m) q := by
    funext a
    cases e : q a <;> simp [mapKey,e,position]
  unfold Holds Stage.Held
  rw [eq]
  constructor
  · rintro ⟨u,v,a,f⟩
    exact ⟨u,v,fun j z e => a j _ (by simp [mapKey,e]),f⟩
  · rintro ⟨u,v,a,f⟩
    refine ⟨u,v,?_,f⟩
    intro j z e
    cases g : q j with
    | top => simp [mapKey,g] at e
    | coe w =>
      simp [mapKey,g] at e
      exact e ▸ a j w g

theorem valid (h : d.R i q x y) : i < r+1 ∧ Fits q x ∧ x < y := by
  obtain ⟨m,p⟩ := h
  obtain ⟨a,b,c,e⟩ := d.holds_iff.mp p
  obtain ⟨l,f,t,_⟩ := (atTime K r m).good.valid e
  exact ⟨l,(d.fits c a).mp f,(d.comparison a b).mp t⟩

theorem weaken (h : d.R i q x y) (f : Fits v x) (le : v ≤ q) : d.R i v x y := by
  rcases le.eq_or_lt with rfl|lt
  · exact h
  obtain ⟨m,p⟩ := h
  obtain ⟨n,g⟩ := d.support_time v
  obtain ⟨a,b,c,e⟩ := d.holds_iff.mp (show d.Holds (max m n) i q x y from
    persists (le_max_left _ _) p)
  have z := g (max m n) (le_max_right _ _)
  exact ⟨_,d.holds_iff.mpr ⟨a,b,z,(atTime K r _).good.weak e ((d.fits z a).mpr f)
    (d.key_lt z c lt).le⟩⟩

end Naming
end
end OmegaY.PTO.Fair
#print axioms OmegaY.PTO.Fair.Naming.weaken