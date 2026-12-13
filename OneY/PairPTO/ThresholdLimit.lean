import OneY.PairPTO.ThresholdStage
import OneY.PairPTO.Reflection

/-!
Every sparse request over the union can be included in a full-input firing.
Old prices are invariant on names, so it suffices to wait until the finitely
many label names have appeared. In particular no upper bound on the waiting
time for the separate positive literals has to be assumed.
-/

namespace OneY.PairPTO.Source

open OneY.RootIndexed

variable {r : Nat}

theorem control_time (n : Nat) (f : Nat → Point r) (k cut : Nat) (p u : Point r) :
    ∃ t, p.Alive t ∧ u.Alive t ∧ (∀ i, i < n → (f i).Alive t) ∧
      schedule t = ⟨k,p.name,(f cut).name,u.name⟩ := by
  obtain ⟨i,hi⟩ := p.born
  obtain ⟨j,hj⟩ := u.born
  obtain ⟨s,hs⟩ := Point.born_by f n
  obtain ⟨t,ht,e⟩ := fair ⟨k,p.name,(f cut).name,u.name⟩ (max i (max j s))
  exact ⟨t, Point.Alive.mono hi (by omega), Point.Alive.mono hj (by omega),
    fun x hx => (hs x hx).mono (by omega), e⟩

theorem reflection (r : Nat) :
    FiniteReflection (@lt r) (fun _ => True) (@rel r) := by
  intro G cut k p u f needs hc hf _ hfu hcPay hval hadm hneed
  obtain ⟨t,hp,hu,ha,e⟩ := control_time G.size f k cut p u
  let a : Request := ⟨k,p.name,(f cut).name,u.name⟩
  let s := stage r t
  have h : s.Edge a.k a.p a.c a.u := rel_at hp (ha cut hc) hu hcPay
  have ef : stage r (t+1) = s.fire a h := stage_fire e h
  have below : ∀ i, i < G.size → s.Before (f i).name a.u :=
    fun i hi => lt_at (ha i hi) hu (hfu i hi)
  let g : Nat → Point r := fun i =>
    if hi : i < G.size then
      ⟨s.read a (f i).name, t+1,
        by rw [ef]; exact s.read_lt a h (below i hi)⟩
    else f i
  have gn : ∀ i, i < G.size → (g i).name = s.read a (f i).name := by
    intro i hi
    unfold g
    erw [dif_pos hi]
    rfl
  refine ⟨g, ⟨fun _ _ => trivial, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hi := Nat.lt_trans hij hj
    refine ⟨t+1, ?_⟩
    rw [ef,gn i hi,gn j hj]
    exact s.read_before a h (below i hi) (below j hj)
      (lt_at (ha i hi) (ha j hj) (hf.ordered i j hij hj))
  · intro d hd
    obtain ⟨h₁,h₂,h₃⟩ := G.valid d hd
    have hroot := Nat.lt_of_le_of_lt h₁ (Nat.lt_trans h₂ h₃)
    have hparent := Nat.lt_trans h₂ h₃
    refine ⟨t+1, ?_⟩
    rw [ef,gn d.root hroot,gn d.parent hparent,gn d.child h₃]
    exact s.read_edge a h (below _ hroot) (below _ hparent) (below _ h₃)
      (rel_at (ha _ hroot) (ha _ hparent) (ha _ h₃) (hf.relations d hd))
  · intro i hi
    have hi' := Nat.lt_trans hi hc
    have hb : s.pos (f i).name < s.pos a.c :=
      (lt_at (ha i hi') (ha _ hc) (hf.ordered i cut hi hc)).2.2
    apply Point.ext
    rw [gn i hi',Stage.read,if_pos hb]
  · intro i hi
    refine ⟨t+1, ?_⟩
    rw [ef,gn i hi]
    exact s.read_below a h (below i hi)
  · intro d hd
    obtain ⟨h₁,h₂⟩ := hval d hd
    have hroot := Nat.lt_of_le_of_lt h₁ h₂
    refine ⟨t+1, ?_⟩
    rw [ef,gn d.root hroot,gn d.parent h₂]
    refine s.read_template a h (below _ hroot) (below _ h₂)
      (rel_at (ha _ hroot) (ha _ h₂) hu (hneed d hd)) ?_
    rcases hadm d hd with low | ⟨eq,_,strict⟩
    · exact .inl low
    · exact .inr ⟨eq,lt_at (ha _ hroot) hp strict⟩

/-- The limit of the concrete, fair complete-input construction satisfies
the semantic pair clauses, without any hypothesis on its well-foundedness. -/
def pair (r : Nat) : Pair r (@lt r) where
  rel := rel
  left := left r
  right := right r
  ordered := lt_initial r
  shape := rel_shape
  weaken := rel_weaken
  initial := fun _ hk => rel_initial hk
  reflect := reflection r

end OneY.PairPTO.Source
