import OneYTruth.OmegaPTO.FairNames

/-! Every finite family is present together by some stage. We reflect
the full prefix at a later occurrence of the control and restrict its
response to the requested indices. -/
namespace OmegaY.PTO.Fair.Naming
open Keys
noncomputable section
variable {X : Type} [LinearOrder X] {K r m n : Nat} (d : Naming K r X)

theorem gather {B : Type} [Finite B] (J : B → Nat) (Q : B → Key K X) (x y : B → X) :
    ∃ n, ∀ m, n ≤ m → ∀ a, d.R (J a) (Q a) (x a) (y a) →
      d.Holds m (J a) (Q a) (x a) (y a) := by
  apply eventually
  intro a
  by_cases h : d.R (J a) (Q a) (x a) (y a)
  · obtain ⟨n,v⟩ := h
    exact ⟨n,fun _ l _ => persists l v⟩
  · exact ⟨0,fun _ _ p => (h p).elim⟩

theorem supported_eval (f : Fin n → X) (t : Template K n) (s : ∀ a, d.Seen m (f a)) :
    d.Support m (eval t f) := by
  intro i x e
  cases l : t i with
  | none => simp [eval,l] at e
  | some a => simp [eval,l] at e; exact e ▸ s a

def take (K r m : Nat) (d : Naming K r X) (x : X) : X :=
  d.name.symm ((event K r m).read (d.name x))

theorem taken {f : Fin n → X} {u : X} (a : ∀ z, d.Seen m (f z)) (b : ∀ z, f z < u)
    (e : (event K r m).y = d.name u) (z : Fin n) :
    d.Seen (m+1) (take K r m d (f z)) ∧
    d.position (m+1) (take K r m d (f z)) = d.position m (f z) := by
  have h := (event K r m).ok.2.1
  rw [e] at h
  have below : (atTime K r m).Before (d.name (f z)) (event K r m).y := by
    rw [e]
    exact ⟨a z,h,(d.comparison (a z) h).mpr (b z)⟩
  unfold Seen position take
  rw [Equiv.apply_symm_apply,next]
  exact (event K r m).copied below

theorem reflect (f : Fin n → X) (c : Fin n) {i q u}
    (s : StrictMono f) (b : ∀ a, f a < u) (p : d.R i q (f c) u) :
    ∃ g : Fin n → X, StrictMono g ∧ (∀ a, g a < f c) ∧ (∀ a, a < c → g a = f a) ∧
      (∀ j (t : Template K n) a z, d.R j (eval t f) (f a) (f z) →
        d.R j (eval t g) (g a) (g z)) ∧
      (∀ j (t : Template K n) a, Earlier j (eval t f) i q →
        d.R j (eval t f) (f a) u → d.R j (eval t g) (g a) (f c)) := by
  obtain ⟨m₁,h₁⟩ := d.gather (fun a : Fin (r+1) × Template K n × Fin n × Fin n => a.1.val)
    (fun a => eval a.2.1 f) (fun a => f a.2.2.1) (fun a => f a.2.2.2)
  obtain ⟨m₂,h₂⟩ := d.gather (fun a : Fin (r+1) × Template K n × Fin n => a.1.val)
    (fun a => eval a.2.1 f) (fun a => f a.2.2) (fun _ => u)
  obtain ⟨m₃,h₃⟩ := eventually (fun m a => d.Seen m (f a))
    (fun a => ⟨d.name (f a),fun _ l => by_time l⟩)
  obtain ⟨m₀,h₀⟩ := p
  let l := max (max m₁ m₂) (max m₃ m₀)
  obtain ⟨m,ml,I,Q,C,U⟩ := receive (persists (show m₀ ≤ l by unfold l; omega) h₀)
  have seen := h₃ m (by unfold l at ml; omega)
  obtain ⟨hc,hu,sq,_⟩ := d.holds_iff.mp (show d.Holds m i q (f c) u from
    persists (by unfold l at ml; omega) h₀)
  let v := event K r m
  let g := take K r m d ∘ f
  have a (z) : d.Seen (m+1) (g z) ∧ d.position (m+1) (g z) = d.position m (f z) :=
    d.taken seen b U z
  have cut : v.c = d.position m (f c) := congrArg (atTime K r m).pos C
  have target : v.u = d.position m u := congrArg (atTime K r m).pos U
  have low (z) : d.position m (f z) < v.u :=
    ((d.comparison (seen z) hu).mpr (b z)).trans_eq target.symm
  have hc' := d.seen_mono hc (Nat.le_succ _)
  have cp : d.position (m+1) (f c) = old v.c v.u v.c :=
    (v.position hc).trans (congrArg (old v.c v.u) cut.symm)
  have tk (t : Template K n) :
      mapKey (d.position (m+1)) (eval t g) = mapKey (d.position m) (eval t f) := by
    rw [map_eval,map_eval,show d.position (m+1) ∘ g = d.position m ∘ f from funext fun z => (a z).2]
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro z w zw
    apply (d.comparison (a z).1 (a w).1).mp
    rw [(a z).2,(a w).2]
    exact (d.comparison (seen z) (seen w)).mpr (s zw)
  · intro z
    apply (d.comparison (a z).1 hc').mp
    rw [(a z).2,cp,old_cut v.cu]
    exact low z
  · intro z zc
    have l : d.position m (f z) < v.c :=
      ((d.comparison (seen z) hc).mpr (s zc)).trans_eq cut.symm
    apply d.name.injective
    apply (atTime K r (m+1)).unique (a z).1 (d.seen_mono (seen z) (Nat.le_succ _))
    exact (a z).2.trans ((old_lt (u:=v.u) l).symm.trans (v.position (seen z)).symm)
  · intro j t z w h
    have h' := h₁ m (by unfold l at ml; omega) (⟨j,(d.valid h).1⟩,t,z,w) h
    have e := (d.holds_iff.mp h').2.2.2
    refine ⟨m+1,d.holds_iff.mpr ⟨(a z).1,(a w).1,
      d.supported_eval g t (fun j => (a j).1),?_⟩⟩
    rw [tk,(a z).2,(a w).2]
    exact ⟨((atTime K r m).good.valid e).2.1,_,.internal e (low w),le_rfl⟩
  · intro j t z early h
    have h' := h₂ m (by unfold l at ml; omega) (⟨j,(d.valid h).1⟩,t,z) h
    have e : (atTime K r m).A j (mapKey (d.position m) (eval t f)) (d.position m (f z)) v.u :=
      target.symm ▸ (d.holds_iff.mp h').2.2.2
    have k : v.key = mapKey (d.position m) q := by
      unfold Stage.Move.key
      rw [show v.q = _ from Q]
      funext a
      cases z : q a <;> simp [mapKey,z,position]
    have earlier : Earlier j (mapKey (d.position m) (eval t f)) v.i v.key := by
      rw [k,show v.i = i from I]
      exact early.imp_right fun ⟨e,p⟩ => ⟨e,d.key_lt (d.supported_eval f t seen) sq p⟩
    refine ⟨m+1,d.holds_iff.mpr ⟨(a z).1,hc',d.supported_eval g t (fun j => (a j).1),?_⟩⟩
    rw [tk,(a z).2,cp]
    exact ⟨((atTime K r m).good.valid e).2.1,_,.endpoint e earlier,le_rfl⟩

def witness : Bands K (r+1) X where
  R := d.R
  p := d.name.symm 0
  E := d.name.symm 1
  lt := (d.ord _ _).mpr (by simp only [Equiv.apply_symm_apply]; exact ⟨0,by exact ⟨Nat.zero_lt_succ _,Nat.lt_succ_self 1,Nat.lt_succ_self 0⟩⟩)
  valid := d.valid
  weaken := d.weaken
  initial := by
    intro i l
    refine ⟨0,?_⟩
    unfold Holds
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ⟨Nat.zero_lt_succ _,Nat.lt_succ_self 1,by intro j z h; simp [mapKey,high] at h,
      l,high_fits _,rfl,rfl⟩
  reflect := d.reflect

end
end OmegaY.PTO.Fair.Naming
#print axioms OmegaY.PTO.Fair.Naming.witness
