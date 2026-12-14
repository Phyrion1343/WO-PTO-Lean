import OneYTruth.Gap.HullTriangle
import OneYTruth.Gap.HistoryScan

/-!
# Ordinal descriptions of head objects

A finite description may introduce an ordinal, form a Kuratowski
pair, adjoin a new element, or take the extension of a definition
over a certified old row. For the last operation row coherence is
essential. A partial graph may contain many descriptions of a single
object. Every description determines at most one value.
-/
namespace OmegaY.PTO.Gap.Thin.HullCatalog
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock HullTriangle BoundedDef
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {Γ : Set (X → U)}
  {s t : Old V} {x y u v : O H}

noncomputable def tag0 (H : HeadData V) := zero H
noncomputable def tag1 (H : HeadData V) := next H (tag0 H)
noncomputable def tag2 (H : HeadData V) := next H (tag1 H)
noncomputable def tag3 (H : HeadData V) := next H (tag2 H)
noncomputable def ordinal (i : O H) := combine (tag0 H) i
noncomputable def pair (i j : O H) := combine (tag1 H) (combine i j)
noncomputable def insert (i j : O H) := combine (tag2 H) (combine i j)
noncomputable def define (b i j : O H) := combine (tag3 H) (combine b (combine i j))

def Run (H : HeadData V) (i : O H) (a d t : Old V) :=
  ∃ c g b, Levels.History.Runs (part V) c g b ∧ Levels.Row (part V) g (obj H i) a d t

def Describes (H : HeadData V) (i : O H) (f p x : Old V) :=
  ∃ a d t, Run H i a d t ∧ Levels.Defines (part V) (Truth.tests (part V)) a d t f p x

def Add (V : ℕ → U → U → Prop) (x y z : U) :=
  ∀ t, Mem V t z ↔ Mem V t x ∨ t = y

def Edge (t : Old V) (i : O H) (y : Old V) :=
  Graph.Entry (part V) t (obj H i) y

def Action (H : HeadData V) (t : Old V) (a : O H) (z : Old V) :=
  (∃ i, ordinal i = a ∧ obj H i = z) ∨
  (∃ i j x y, pair i j = a ∧ Edge t i x ∧ Edge t j y ∧ Graph.Pair (part V) z x y) ∨
  (∃ i j x y, insert i j = a ∧ Edge t i x ∧ Edge t j y ∧ Add (part V) x y z) ∨
  (∃ b i j x y, define b i j = a ∧ Edge t i x ∧ Edge t j y ∧ Describes H b x y z)

def Good (H : HeadData V) (t : Old V) :=
  ∀ a z, Edge t a z → Action H t a z

def Value (H : HeadData V) (a : O H) (z : Old V) :=
  ∃ t, Good H t ∧ Edge t a z

def Covered (H : HeadData V) (z : Old V) := ∃ a, Value H a z

def window (H : HeadData V) : Parse.Window (part V) V where
  toPassage := Parse.Bound.includeHead H
  read := Parse.well_old H
  nums := fun h => ⟨⟨_,H.closed H.shared (h _ H.least.1)⟩,rfl⟩

theorem transfer (H : HeadData V) {c g b : Old V}
    (h : Levels.History.Runs (part V) c g b) :
    Levels.History.Runs V c.val g.val b.val :=
  ((window H).history_absolute H _ _ _).mp h

theorem same {i : O H} {a d t b e r : Old V} (h : Run H i a d t) (k : Run H i b e r) :
    a = b ∧ d = e ∧ t = r := by
  obtain ⟨c,g,l,s,p⟩ := h
  obtain ⟨c',g',l',s',p'⟩ := k
  have tr := transfer H s
  have tr' := transfer H s'
  have x := ((window H).record _ _ _ _ _).mp p
  have y := ((window H).record _ _ _ _ _).mp p'
  have z := Levels.History.coherent H tr tr' (tr.2.2.2.1 _ _ _ _ x).1
    (tr'.2.2.2.1 _ _ _ _ y).1
  obtain ⟨l,m,n⟩ := (tr'.2.2.2.1 _ _ _ _ y).2.1 _ _ _ ((z _ _ _).mp x)
  exact ⟨Subtype.ext l,Subtype.ext m,Subtype.ext n⟩

theorem describes_unique {i : O H} {f p x y : Old V}
    (l : Describes H i f p x) (r : Describes H i f p y) : x = y := by
  obtain ⟨a,d,t,s,f⟩ := l
  obtain ⟨b,e,u,s',g⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := same s s'
  exact Image.ext H.model fun z => (f z).trans (g z).symm

theorem Action.mono {a : O H} {z : Old V}
    (m : ∀ (i : O H) x, Edge s i x → Edge t i x) (h : Action H s a z) : Action H t a z := by
  rcases h with b|⟨i,j,x,y,e,p,q,r⟩|⟨i,j,x,y,e,p,q,r⟩|⟨b,i,j,x,y,e,p,q,r⟩
  · exact .inl b
  · exact .inr (.inl ⟨i,j,x,y,e,m i x p,m j y q,r⟩)
  · exact .inr (.inr (.inl ⟨i,j,x,y,e,m i x p,m j y q,r⟩))
  exact .inr (.inr (.inr ⟨b,i,j,x,y,e,m i x p,m j y q,r⟩))

theorem extend {a : O H} {z : Old V} (g : Good H t) (h : Action H t a z) :
    Value H a z := by
  obtain ⟨u,p⟩ := NatPlus.extend H.model t (obj H a) z
  have lift (i : O H) (x) (e : Edge t i x) : Edge u i x := (p _ _).mpr (.inl e)
  refine ⟨u,fun i x e => ?_,(p _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  rcases (p _ _).mp e with l|⟨l,rfl⟩
  · exact Action.mono lift (g _ _ l)
  obtain rfl := obj_inj H l
  exact Action.mono lift h

theorem join {a b : O H} {x y : Old V} (h : Value H a x) (k : Value H b y) :
    ∃ t, Good H t ∧ Edge t a x ∧ Edge t b y := by
  obtain ⟨s,p,l⟩ := h
  obtain ⟨t,q,r⟩ := k
  obtain ⟨u,w⟩ := PairLex.combine H.model s t
  have left (i : O H) (z) (e : Edge s i z) : Edge u i z := by
    obtain ⟨m,b,g⟩ := e
    exact ⟨m,(w _).mpr (.inl b),g⟩
  have right (i : O H) (z) (e : Edge t i z) : Edge u i z := by
    obtain ⟨m,b,g⟩ := e
    exact ⟨m,(w _).mpr (.inr b),g⟩
  refine ⟨u,fun i z e => ?_,left _ _ l,right _ _ r⟩
  obtain ⟨m,b,g⟩ := e
  rcases (w _).mp b with h|h
  · exact Action.mono left (p i z ⟨m,h,g⟩)
  exact Action.mono right (q i z ⟨m,h,g⟩)

theorem covered_ord (a : O H) : Covered H (obj H a) := by
  have h : Good H (obj H (zero H)) := by
    rintro i z ⟨m,b,_⟩
    exact (empty H m b).elim
  exact ⟨ordinal a,extend h (.inl ⟨a,rfl,rfl⟩)⟩

theorem covered_pair {x y z : Old V} (p : Covered H x) (q : Covered H y)
    (h : Graph.Pair (part V) z x y) : Covered H z := by
  obtain ⟨i,l⟩ := p
  obtain ⟨j,r⟩ := q
  obtain ⟨t,g,u,v⟩ := join l r
  exact ⟨pair i j,extend g (.inr (.inl ⟨i,j,x,y,rfl,u,v,h⟩))⟩

theorem covered_add {x y z : Old V} (p : Covered H x) (q : Covered H y)
    (h : Add (part V) x y z) : Covered H z := by
  obtain ⟨i,l⟩ := p
  obtain ⟨j,r⟩ := q
  obtain ⟨t,g,u,v⟩ := join l r
  exact ⟨insert i j,extend g (.inr (.inr (.inl ⟨i,j,x,y,rfl,u,v,h⟩)))⟩

theorem covered_by {x y z : Old V} (p : Covered H x) (q : Covered H y)
    (h : Describes H u x y z) : Covered H z := by
  obtain ⟨i,l⟩ := p
  obtain ⟨j,r⟩ := q
  obtain ⟨t,g,a,b⟩ := join l r
  exact ⟨define u i j,extend g (.inr (.inr (.inr ⟨u,i,j,x,y,rfl,a,b,h⟩)))⟩

theorem runs_def {c g a : X → Old V} (H : HeadData V)
    (l : Term Γ (fun t => (c t).val)) (r : Term Γ (fun t => (g t).val))
    (p : Term Γ (fun t => (a t).val)) :
    Def V Γ (fun z => Levels.History.Runs (part V) (c z) (g z) (a z)) := by
  let σ := fun i (z : X) => if i = 0 then c z else if i = 1 then g z else a z
  have ok (i) : Term Γ (fun t => (σ i t).val) := by
    unfold σ; split_ifs <;> first | exact l | exact r | exact p
  exact (Def.head H (Levels.Syntax.history_matrix Truth.checks) σ ok).congr fun _ =>
    Levels.history_real (Truth.checked _)

theorem row_def {g : X → Old V} {i : X → O H} {a d t : X → Old V}
    (gl : Term Γ (fun z => (g z).val)) (il : Term Γ (fun z => mark (i z)))
    (al : Term Γ (fun z => (a z).val)) (dl : Term Γ (fun z => (d z).val))
    (tl : Term Γ (fun z => (t z).val)) :
    Def V Γ (fun z => Levels.Row (part V) (g z) (obj H (i z)) (a z) (d z) (t z)) := by
  let σ := fun n (z : X) => if n = 1 then g z else if n = 3 then obj H (i z) else
    if n = 4 then a z else if n = 5 then d z else t z
  have ok (n) : Term Γ (fun z => (σ n z).val) := by
    unfold σ; split_ifs <;> first | exact gl | exact il | exact al | exact dl | exact tl
  have m : Matrix false (Levels.atRow 3 4 5 6) := .exists' _ rfl (.both (.mem _ _)
    (.exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
      (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))))))
  exact (Def.head H m σ ok).congr fun _ => Levels.atRow_real 3 4 5 6

theorem run_def {i : X → O H} {a d t : X → Old V}
    (il : Term Γ (fun z => mark (i z)))
    (al : Term Γ (fun z => (a z).val)) (dl : Term Γ (fun z => (d z).val))
    (tl : Term Γ (fun z => (t z).val)) :
    Def V Γ (fun z => Run H (i z) (a z) (d z) (t z)) := by
  refine exOld H ?_
  intro Y Δ π m c l
  refine exOld H ?_
  intro Z Θ ρ n g r
  refine exOld H ?_
  intro S Λ τ b y s
  let j := m.trans (n.trans b)
  exact (runs_def H ((n.trans b).term l) (b.term r) s).and
    (row_def (b.term r) (j.term il) (j.term al) (j.term dl) (j.term tl))

theorem defines_def (H : HeadData V) {a d t f p y : X → Old V}
    (al : Term Γ (fun z => (a z).val)) (dl : Term Γ (fun z => (d z).val))
    (tl : Term Γ (fun z => (t z).val)) (fl : Term Γ (fun z => (f z).val))
    (pl : Term Γ (fun z => (p z).val)) (yl : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => Levels.Defines (part V) (Truth.tests (part V))
      (a z) (d z) (t z) (f z) (p z) (y z)) := by
  let σ := fun n (z : X) => if n = 8 then a z else if n = 9 then d z else
    if n = 10 then t z else if n = 12 then f z else if n = 13 then p z else y z
  have ok (n) : Term Γ (fun z => (σ n z).val) := by
    unfold σ; split_ifs <;> first | exact al | exact dl | exact tl | exact fl | exact pl | exact yl
  have m : Matrix false (Levels.defines Truth.checks) :=
    Val.all_matrix _ (Val.iff_matrix (.mem _ _) (.both (.mem _ _) (.exists' _ rfl
      (.both (.mem _ _) (.both Truth.checks.changePure (Pure.entry_matrix _ _ _))))))
  exact (Def.head H m σ ok).congr fun _ => Levels.Reads.defines_real (Truth.checked _)

theorem describes_def {i : X → O H} {f p y : X → Old V}
    (il : Term Γ (fun z => mark (i z)))
    (fl : Term Γ (fun z => (f z).val)) (pl : Term Γ (fun z => (p z).val))
    (yl : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => Describes H (i z) (f z) (p z) (y z)) := by
  refine exOld H ?_
  intro Y Δ π m a l
  refine exOld H ?_
  intro Z Θ ρ n d r
  refine exOld H ?_
  intro S Λ τ b t s
  let j := m.trans (n.trans b)
  exact (run_def (j.term il) ((n.trans b).term l) (b.term r) s).and
    (defines_def H ((n.trans b).term l) (b.term r) s (j.term fl) (j.term pl) (j.term yl))

theorem add_def (H : HeadData V) {a b y : X → Old V}
    (al : Term Γ (fun z => (a z).val)) (bl : Term Γ (fun z => (b z).val))
    (yl : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => Add (part V) (a z) (b z) (y z)) := by
  refine allOld H ?_
  intro Y Δ π m t s
  exact (mem_old_def s (m.term yl)).iff
    ((mem_old_def s (m.term al)).or (eq_old_def s (m.term bl)))

theorem tagged_def (tag : O H) {i j a : X → O H}
    (l : Term Γ (fun z => mark (i z))) (r : Term Γ (fun z => mark (j z)))
    (b : Term Γ (fun z => mark (a z))) :
    Def V Γ (fun z => combine tag (combine (i z) (j z)) = a z) := by
  have q : Def V Γ (fun z => ∃ y, combine (i z) (j z) = y ∧ combine tag y = a z) := by
    refine exOrd ?_
    intro Y Δ π m t s
    exact (combine_def (m.term l) (m.term r) s).and
      (combine_def (x := fun _ => tag) (Term.const _) s (m.term b))
  exact q.congr fun _ => by simp

theorem define_def {i j a b : X → O H}
    (k : Term Γ (fun z => mark (b z))) (l : Term Γ (fun z => mark (i z)))
    (r : Term Γ (fun z => mark (j z))) (s : Term Γ (fun z => mark (a z))) :
    Def V Γ (fun z => define (b z) (i z) (j z) = a z) := by
  have q : Def V Γ (fun z => ∃ y, combine (i z) (j z) = y ∧
      combine (tag3 H) (combine (b z) y) = a z) := by
    refine exOrd ?_
    intro Y Δ π m t e
    exact (combine_def (m.term l) (m.term r) e).and
      (tagged_def (tag3 H) (m.term k) e (m.term s))
  exact q.congr fun _ => by simp [define]

theorem edge_def {t y : X → Old V} {i : X → O H}
    (l : Term Γ (fun z => (t z).val)) (r : Term Γ (fun z => mark (i z)))
    (s : Term Γ (fun z => (y z).val)) :
    Def V Γ (fun z => Edge (t z) (i z) (y z)) :=
  entry_old_def (H := H) (x := obj H ∘ i) l r s

theorem action_def {t z : X → Old V} {a : X → O H}
    (l : Term Γ (fun x => (t x).val)) (r : Term Γ (fun x => mark (a x)))
    (s : Term Γ (fun x => (z x).val)) :
    Def V Γ (fun x => Action H (t x) (a x) (z x)) := by
  unfold Action
  refine Def.or ?_ (Def.or ?_ (Def.or ?_ ?_))
  · refine exOrd ?_
    intro Y Δ π m i u
    exact (combine_def (x := fun _ => tag0 H) (Term.const _) u (m.term r)).and
      (eq_old_def (x := obj H ∘ i) u (m.term s))
  · refine exOrd ?_
    intro Y Δ π m i u
    refine exOrd ?_
    intro Z Θ ρ n j v
    refine exOld H ?_
    intro W Λ τ o x p
    refine exOld H ?_
    intro S Ω μ h y q
    let a' := o.trans h
    let b' := n.trans a'
    let c' := m.trans b'
    let d' := c'
    exact (tagged_def (tag1 H) (b'.term u) (a'.term v) (d'.term r)).and
      ((edge_def (d'.term l) (b'.term u) (h.term p)).and
        ((edge_def (d'.term l) (a'.term v) q).and
          (pair_old_def (H := H) (d'.term s) (h.term p) q)))
  · refine exOrd ?_
    intro Y Δ π m i u
    refine exOrd ?_
    intro Z Θ ρ n j v
    refine exOld H ?_
    intro W Λ τ o x p
    refine exOld H ?_
    intro S Ω μ h y q
    let a' := o.trans h
    let b' := n.trans a'
    let c' := m.trans b'
    let d' := c'
    exact (tagged_def (tag2 H) (b'.term u) (a'.term v) (d'.term r)).and
      ((edge_def (d'.term l) (b'.term u) (h.term p)).and
        ((edge_def (d'.term l) (a'.term v) q).and
          (add_def H (h.term p) q (d'.term s))))
  · refine exOrd ?_
    intro B Θ₀ φ f b k
    refine exOrd ?_
    intro Y Δ π m i u
    refine exOrd ?_
    intro Z Θ ρ n j v
    refine exOld H ?_
    intro W Λ τ o x p
    refine exOld H ?_
    intro S Ω μ h y q
    let a' := o.trans h
    let b' := n.trans a'
    let c' := m.trans b'
    let d' := f.trans c'
    exact (define_def (c'.term k) (b'.term u) (a'.term v) (d'.term r)).and
      ((edge_def (d'.term l) (b'.term u) (h.term p)).and
        ((edge_def (d'.term l) (a'.term v) q).and
          (describes_def (c'.term k) (h.term p) q (d'.term s))))

theorem good_def (H : HeadData V) {t : X → Old V}
    (l : Term Γ (fun x => (t x).val)) : Def V Γ (fun x => Good H (t x)) := by
  refine allOrd ?_
  intro Y Δ π m i u
  refine allOld H ?_
  intro Z Θ ρ n z v
  let p := m.trans n
  exact (edge_def (p.term l) (n.term u) v).imp (action_def (p.term l) (n.term u) v)

theorem value_def {i : X → O H} {z : X → Old V}
    (r : Term Γ (fun x => mark (i x))) (s : Term Γ (fun x => (z x).val)) :
    Def V Γ (fun x => Value H (i x) (z x)) := by
  refine exOld H ?_
  intro Y Δ π m t l
  exact (good_def H l).and (edge_def l (m.term r) (m.term s))

theorem covered_def (H : HeadData V) {z : X → Old V}
    (s : Term Γ (fun x => (z x).val)) : Def V Γ (fun x => Covered H (z x)) := by
  refine exOrd ?_
  intro Y Δ π m i r
  exact value_def r (m.term s)

#print axioms same
#print axioms covered_def

theorem action_unique {a : O H} {z z' : Old V} (l : Good H s) (r : Good H t)
    (p : Edge s a z) (q : Edge t a z')
    (ih : ∀ b, b < a → ∀ x y, Value H b x → Value H b y → x = y) :
    z = z' := by
  have combineEq {i j i' j' : O H} (h : combine i j = a) (e : combine i' j' = a) :=
    combine_inj (h.trans e.symm)
  have ordLt : tag0 H < tag1 H := lt_next H _
  have pairLt : tag1 H < tag2 H := lt_next H _
  have addLt : tag2 H < tag3 H := lt_next H _
  have ordAdd := ordLt.trans pairLt
  have ordDef := ordAdd.trans addLt
  have pairDef := pairLt.trans addLt
  have agree (i j : O H) (b : combine i j < a) {x y x' y' : Old V}
      (a₁ : Edge s i x) (a₂ : Edge s j y) (b₁ : Edge t i x') (b₂ : Edge t j y') :
      x = x' ∧ y = y' := by
    obtain ⟨u,v⟩ := combine_lo i j
    exact ⟨ih _ (u.trans b) _ _ ⟨s,l,a₁⟩ ⟨t,r,b₁⟩,ih _ (v.trans b) _ _ ⟨s,l,a₂⟩ ⟨t,r,b₂⟩⟩
  rcases l a z p with ⟨i,e,y⟩|⟨i,j,x,y,e,f,g,h⟩|⟨i,j,x,y,e,f,g,h⟩|⟨b,i,j,x,y,e,f,g,h⟩ <;>
    rcases r a z' q with ⟨i',e',y'⟩|⟨i',j',x',y',e',f',g',h'⟩|⟨i',j',x',y',e',f',g',h'⟩|
      ⟨b',i',j',x',y',e',f',g',h'⟩ <;>
    obtain ⟨eq,sub⟩ := combineEq e e'
  · exact y.symm.trans ((congrArg (obj H) sub).trans y')
  · exact (ordLt.ne eq).elim
  · exact (ordAdd.ne eq).elim
  · exact (ordDef.ne eq).elim
  · exact (ordLt.ne' eq).elim
  · obtain ⟨rfl,rfl⟩ := combine_inj sub
    obtain ⟨rfl,rfl⟩ := agree i j ((combine_lo (tag1 H) _).2.trans_eq e) f g f' g'
    exact Image.pair_unique H.model h h'
  · exact (pairLt.ne eq).elim
  · exact (pairDef.ne eq).elim
  · exact (ordAdd.ne' eq).elim
  · exact (pairLt.ne' eq).elim
  · obtain ⟨rfl,rfl⟩ := combine_inj sub
    obtain ⟨rfl,rfl⟩ := agree i j ((combine_lo (tag2 H) _).2.trans_eq e) f g f' g'
    exact Image.ext H.model fun w => (h w).trans (h' w).symm
  · exact (addLt.ne eq).elim
  · exact (ordDef.ne' eq).elim
  · exact (pairDef.ne' eq).elim
  · exact (addLt.ne' eq).elim
  obtain ⟨rfl,m⟩ := combine_inj sub
  obtain ⟨rfl,rfl⟩ := combine_inj m
  obtain ⟨rfl,rfl⟩ := agree i j ((combine_lo b _).2.trans
    ((combine_lo (tag3 H) _).2.trans_eq e)) f g f' g'
  exact describes_unique h h'

theorem value_unique {a : O H} {x y : Old V} (p : Value H a x) (q : Value H a y) : x = y := by
  let bad (i : O H) := ∃ x y, Value H i x ∧ Value H i y ∧ ¬x = y
  have d : Def V {mark} bad := by
    refine exOld H ?_
    intro Y Δ π m x l
    refine exOld H ?_
    intro Z Θ ρ n y r
    have i := (m.trans n).term (show Term {mark} (mark (H := H)) from .inl rfl)
    exact (value_def i (n.term l)).and ((value_def i r).and (eq_old_def (n.term l) r).neg)
  by_contra h
  obtain ⟨b,⟨z,z',⟨s,l,h⟩,⟨t,r,k⟩,ne⟩,min⟩ := least_ord d ⟨a,x,y,p,q,h⟩
  exact ne (action_unique l r h k fun i lt x y s t =>
    Classical.byContradiction fun n => min i lt ⟨x,y,s,t,n⟩)

#print axioms value_unique

end OmegaY.PTO.Gap.Thin.HullCatalog
