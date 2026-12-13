import TBMS.PTO.FairOrder

/-! Static levels are unchanged in both the interior and endpoint
copies. The closure rules for already-born atoms are realized by
waiting for the next insertion once the requested level is in range. -/
namespace TBMS.PTO.Fair
open OneY.PairPTO
noncomputable section
variable {L : Nat → Nat → Prop} {i j x y a b m n z : Nat}

def Edge (L : Nat → Nat → Prop) (i x y : Nat) : Prop := ∃ m, (atTime L m).Held i x y

theorem valid (h : Edge L i x y) : Lt L x y := by
  obtain ⟨m,hx,hy,e⟩ := h
  exact ⟨m,hx,hy,((atTime L m).good.valid e).2.1⟩

theorem weaken (h : Edge L i x y) (e : L j i) : Edge L j x y := by
  obtain ⟨m,h⟩ := h
  obtain ⟨a,b,r⟩ := persists (le_max_left m j) h
  let d := event L (max m j)
  refine ⟨max m j+1,a.trans d.grows,b.trans d.grows,?_⟩
  rw [next,d.position a,d.position b]
  exact .weak r (Nat.lt_succ_of_lt (by_time (le_max_right m j))) e

theorem trans (h : Edge L i x y) (e : Edge L i y z) : Edge L i x z := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,e⟩ := e
  obtain ⟨a,b,r⟩ := persists (le_max_left m n) h
  obtain ⟨_,c,s⟩ := persists (le_max_right m n) e
  let d := event L (max m n)
  refine ⟨max m n+1,a.trans d.grows,c.trans d.grows,?_⟩
  rw [next,d.position a,d.position c]
  exact .trans r s

theorem initial (L : Nat → Nat → Prop) (i : Nat) : Edge L i 0 1 := by
  obtain ⟨a,b,_⟩ := (run L i).pulse
  let d := event L i
  refine ⟨i+1,a.trans d.grows,b.trans d.grows,?_⟩
  rw [next,d.position a,d.position b]
  exact .publicEdge (Nat.lt_succ_of_lt (born L i))

theorem gather {B : Type} [Finite B] (J x y : B → Nat) (L : Nat → Nat → Prop) :
    ∃ n, ∀ m, n ≤ m → ∀ a, Edge L (J a) (x a) (y a) →
      (atTime L m).Held (J a) (x a) (y a) := by
  classical
  have one (a : B) : ∃ n, ∀ m, n ≤ m → Edge L (J a) (x a) (y a) →
      (atTime L m).Held (J a) (x a) (y a) := by
    by_cases h : Edge L (J a) (x a) (y a)
    · obtain ⟨n,v⟩ := h
      exact ⟨n,fun _ l _ => persists l v⟩
    · exact ⟨0,fun _ _ p => (h p).elim⟩
  choose t ht using one
  letI := Fintype.ofFinite B
  exact ⟨Finset.univ.sup t,fun m l a h => ht a m
    ((Finset.le_sup (f:=t) (Finset.mem_univ a)).trans l) h⟩

def witness (L : Nat → Nat → Prop) : Static L (Lt L) where
  edge := Edge L
  p := 0
  E := 1
  lt := valid (initial L 0)
  valid := valid
  weaken := weaken
  trans := trans
  initial := initial L
  reflect := by
    intro n f c i u qs s b p
    obtain ⟨m₁,h₁⟩ := gather (fun a : ↥qs × Fin n × Fin n => a.1.val)
      (fun a => f a.2.1) (fun a => f a.2.2) L
    obtain ⟨m₂,h₂⟩ := gather (fun a : ↥qs × Fin n => a.1.val)
      (fun a => f a.2) (fun _ => u) L
    obtain ⟨m₀,h₀⟩ := p
    let l := max (max m₁ m₂) (max (Finset.univ.sup f) m₀)
    obtain ⟨m,ml,Q,C,U⟩ := receive (persists (show m₀ ≤ l by unfold l; omega) h₀)
    have seen (z : Fin n) : f z < (atTime L m).n :=
      by_time ((Finset.le_sup (f:=f) (Finset.mem_univ z)).trans (by unfold l at ml; omega))
    let v := event L m
    let g := v.read ∘ f
    have oldU : u < (atTime L m).n := U ▸ v.ok.2.1
    have low (z) : (atTime L m).pos (f z) < v.u :=
      ((at_iff (seen z) oldU).mp (b z)).trans_eq (congrArg (atTime L m).pos U).symm
    have cut : v.c = (atTime L m).pos (f c) := congrArg (atTime L m).pos C
    have hc' := (seen c).trans v.grows
    have cp : (atTime L (m+1)).pos (f c) = old v.c v.u v.c :=
      (v.position (seen c)).trans (congrArg (old v.c v.u) cut.symm)
    have a (z) : g z < (atTime L (m+1)).n ∧
        (atTime L (m+1)).pos (g z) = (atTime L m).pos (f z) :=
      v.copied ⟨seen z,v.ok.2.1,low z⟩
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro z w zw
      apply (at_iff (a z).1 (a w).1).mpr
      rw [(a z).2,(a w).2]
      exact (at_iff (seen z) (seen w)).mp (s z w zw)
    · intro z
      apply (at_iff (a z).1 hc').mpr
      rw [(a z).2,cp,old_cut v.cu]
      exact low z
    · intro z zc
      have t : (atTime L m).pos (f z) < v.c :=
        ((at_iff (seen z) (seen c)).mp (s z c zc)).trans_eq cut.symm
      apply (atTime L (m+1)).unique (a z).1 ((seen z).trans v.grows)
      exact (a z).2.trans ((old_lt (u:=v.u) t).symm.trans (v.position (seen z)).symm)
    · intro j jq z w h
      have h' := h₁ m (by unfold l at ml; omega) (⟨j,jq⟩,z,w) h
      refine ⟨m+1,(a z).1,(a w).1,?_⟩
      rw [(a z).2,(a w).2]
      exact .copy h'.2.2 (low w)
    · intro j jq early z h
      have h' := h₂ m (by unfold l at ml; omega) (⟨j,jq⟩,z) h
      have e : (atTime L m).A j ((atTime L m).pos (f z)) v.u :=
        by rw [show v.u = (atTime L m).pos u from congrArg (atTime L m).pos U]; exact h'.2.2
      refine ⟨m+1,(a z).1,hc',?_⟩
      rw [(a z).2,cp]
      exact .endpoint e (Q.symm ▸ early)

end
end TBMS.PTO.Fair
#print axioms TBMS.PTO.Fair.witness
